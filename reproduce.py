"""Cross-platform one-command reproducibility verifier (Python 3 stdlib only).

Works identically on Windows, Linux, and macOS after `git clone`.

Checks:
  1. `preprint/verify_1e19_sample.py` (embedded Top survivors for 10^19, 10^20, 10^21 + random primes in [5e18, 1e19], [5e19, 1e20], [5e20, 1e21]).
  2. Pure-Lean 4 native verifier (`lean4/verified_checker`) build / locate, source scan, all-declaration axiom audit, and built-in `leanchecker` kernel replay.
  3. Infinite-class composite certificate audit: `9,859 / 9,859 PASS` on `data/audit_composite_certs.tsv`.
  4. Negative tamper tests: altered witness (`d-1`) and altered cert (`rem-1`) MUST both exit non-zero.
  5. Full `522,782 / 522,782` witness check (via `--witnesses-archive`, `--witnesses-dir`, or local `archive_runtime/campaign_shards/1e19_g9_m31_doublecheck`).
  6. Cross-platform C compilation check of core engines (plus `-ftrapv -Werror` for `stage18_hardened_1e19_engine.c`) and CUDA v4 host syntax/CPU-emulation self-test (`src/cuda/stage24_l4_cuda_v4.cu`).
  7. Optional `--full-lean` / `--full-lean-only` (builds `lean4/` Mathlib 4 library + `StatementAudit.lean`, runs `Lean.collectAxioms` over every declaration, and replays `.olean` files with built-in `leanchecker`).
  8. Optional `--figures` (regenerates 4 vector PDFs via `preprint/generate_figures.py`) and `--pdf` (compiles English & Chinese LaTeX preprints).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent
DATA_DIR = REPO_ROOT / "data"
PREPRINT_DIR = REPO_ROOT / "preprint"
SRC_C_DIR = REPO_ROOT / "src" / "c"
SRC_CUDA_DIR = REPO_ROOT / "src" / "cuda"
CHECKER_DIR = REPO_ROOT / "lean4" / "verified_checker"
LEAN4_DIR = REPO_ROOT / "lean4"
RUNTIME_BIN = REPO_ROOT / "archive_runtime" / "bin"
DEFAULT_WITNESS_DIR = REPO_ROOT / "archive_runtime" / "campaign_shards" / "1e19_g9_m31_doublecheck"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_LEAN_TOKENS_RE = re.compile(r"\b(sorry|admit|native_decide|implemented_by|unsafe|axiom|extern)\b")


def find_lake() -> Path | None:
    w = shutil.which("lake")
    if w:
        return Path(w)
    elan_bin = Path.home() / ".elan" / "bin"
    for nm in ("lake.exe", "lake"):
        p = elan_bin / nm
        if p.exists():
            return p
    return None


def find_gcc() -> Path | None:
    for cand in ("gcc", "cc"):
        w = shutil.which(cand)
        if w:
            return Path(w)
    if os.name == "nt":
        wg = Path.home() / "AppData" / "Local" / "Microsoft" / "WinGet" / "Packages"
        if wg.is_dir():
            matches = sorted(wg.glob("*WinLibs*/mingw64/bin/gcc.exe"))
            if matches:
                return matches[-1]
    return None


def find_gpp() -> Path | None:
    for cand in ("g++", "c++"):
        w = shutil.which(cand)
        if w:
            return Path(w)
    if os.name == "nt":
        wg = Path.home() / "AppData" / "Local" / "Microsoft" / "WinGet" / "Packages"
        if wg.is_dir():
            matches = sorted(wg.glob("*WinLibs*/mingw64/bin/g++.exe"))
            if matches:
                return matches[-1]
    return None


def find_checker_exe() -> Path | None:
    names = ("es_verified_checker.exe", "es_verified_checker") if os.name == "nt" else ("es_verified_checker",)
    bases = (
        CHECKER_DIR / ".lake" / "build" / "bin",
        RUNTIME_BIN,
    )
    for base in bases:
        for nm in names:
            p = base / nm
            if p.exists():
                return p
    return None


def run_cmd(cmd: list[str], cwd: Path, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        cmd,
        cwd=str(cwd),
        env=env,
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
        check=False,
    )


def record(results: list[tuple[str, str, str]], name: str, status: str, detail: str) -> None:
    results.append((name, status, detail))
    print(f"[{status:4s}] {name}: {detail}", flush=True)


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean line comments, nested block comments, and string literals (preserving newlines)."""
    out: list[str] = []
    i, n = 0, len(src)
    block_depth = 0
    in_str = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth == 0 and not in_str and ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
        elif not in_str and ch == "/" and nxt == "-":
            block_depth += 1
            i += 2
        elif block_depth > 0 and ch == "-" and nxt == "/":
            block_depth -= 1
            i += 2
        elif block_depth > 0:
            if ch == "\n":
                out.append("\n")
            i += 1
        elif ch == '"':
            in_str = not in_str
            out.append(" ")
            i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append("\n")
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def scan_lean_sources() -> tuple[bool, str]:
    lean_files = sorted(p for p in LEAN4_DIR.rglob("*.lean") if ".lake" not in p.parts)
    if not lean_files:
        return False, f"no .lean files found under {LEAN4_DIR}"
    hits: list[str] = []
    for p in lean_files:
        clean = strip_lean_comments_and_strings(p.read_text(encoding="utf-8"))
        for lineno, line in enumerate(clean.splitlines(), start=1):
            for m in FORBIDDEN_LEAN_TOKENS_RE.finditer(line):
                hits.append(f"{p.relative_to(REPO_ROOT)}:{lineno}:{m.group(0)}")
    if hits:
        return False, "forbidden tokens found: " + ", ".join(hits[:12])
    return (
        True,
        f"{len(lean_files)}/{len(lean_files)} .lean files clean (no sorry/admit/native_decide/unsafe/axiom/extern/implemented_by)",
    )


def verify_print_axioms_output(out_txt: str, expected_count: int) -> tuple[bool, str]:
    if "declaration uses 'sorry'" in out_txt:
        return False, "output reports declaration uses 'sorry'"
    flat = " ".join(out_txt.split())
    dep_matches = re.findall(r"'[^']+' depends on axioms: \[([^\]]*)\]", flat)
    none_matches = re.findall(r"'[^']+' does not depend on any axioms", flat)
    total = len(dep_matches) + len(none_matches)
    if total != expected_count:
        return False, f"expected {expected_count} #print axioms reports, got {total}"
    bad_axioms: list[str] = []
    for grp in dep_matches:
        for ax in grp.split(","):
            ax_clean = ax.strip()
            if ax_clean and ax_clean not in ALLOWED_AXIOMS:
                bad_axioms.append(ax_clean)
    if bad_axioms:
        return False, f"disallowed axioms: {sorted(set(bad_axioms))}"
    return True, f"{total}/{expected_count} #print axioms reports within standard whitelist"


def run_all_decls_axiom_audit(
    lake: Path,
    proj_dir: Path,
    modules: list[str],
    env: dict[str, str],
) -> tuple[bool, str]:
    imports = "\n".join(f"import {m}" for m in modules)
    targets = ", ".join(f"`{m}" for m in modules)
    audit_code = (
        "import Lean.Elab.Command\n"
        "import Lean.Util.CollectAxioms\n"
        f"{imports}\n\n"
        "open Lean Elab Command in\n"
        "#eval show CommandElabM Unit from do\n"
        "  let env ← getEnv\n"
        "  let ok : List Name := [``propext, ``Classical.choice, ``Quot.sound]\n"
        f"  let targets : List Name := [{targets}]\n"
        "  let mut total : Nat := 0\n"
        "  let mut modSeen : Nat := 0\n"
        "  let mut badDecls : Array (Name × Array Name) := #[]\n"
        "  for idx in [0:env.header.moduleNames.size] do\n"
        "    let mod := env.header.moduleNames[idx]!\n"
        "    unless targets.contains mod do continue\n"
        "    modSeen := modSeen + 1\n"
        "    let names := env.header.moduleData[idx]!.constNames\n"
        "    for n in names do\n"
        "      total := total + 1\n"
        "      let axs ← Lean.collectAxioms n\n"
        "      let bad := axs.filter (fun a => !ok.contains a)\n"
        "      if !bad.isEmpty then\n"
        "        badDecls := badDecls.push (n, bad)\n"
        "  if modSeen != targets.length then\n"
        '    throwError m!"AXIOM_AUDIT_MOD_MISMATCH: expected {targets.length}, got {modSeen}"\n'
        "  if !badDecls.isEmpty then\n"
        '    throwError m!"AXIOM_AUDIT_FAILED: {badDecls}"\n'
        '  logInfo m!"AXIOM_AUDIT_OK mods={modSeen} decls={total}"\n'
    )
    with tempfile.TemporaryDirectory(prefix="es_axaudit_") as td:
        audit_file = Path(td) / "AllDeclsAxiomAudit.lean"
        audit_file.write_bytes(audit_code.encode("utf-8"))
        res = run_cmd([str(lake), "env", "lean", str(audit_file)], proj_dir, env=env)
        out = (res.stdout + res.stderr).strip()
        if res.returncode == 0 and "AXIOM_AUDIT_OK" in out:
            ok_lines = [ln.strip() for ln in out.splitlines() if "AXIOM_AUDIT_OK" in ln]
            return True, ok_lines[-1]
        return False, f"rc={res.returncode} | {out[-300:]}"


def main() -> None:
    ap = argparse.ArgumentParser(description="Cross-platform reproducibility suite for erdos-straus-conjecture")
    ap.add_argument("--quick", action="store_true", help="Run standard verification suite (default)")
    ap.add_argument("--witnesses-dir", type=str, default=None, help="Path to extracted 200 witness TSV files")
    ap.add_argument("--witnesses-archive", type=str, default=None, help="Path to witnesses_1e19_g9_m31_522782.tar.gz")
    ap.add_argument("--figures", action="store_true", help="Regenerate 4 vector PDF figures in preprint/figures/")
    ap.add_argument("--pdf", action="store_true", help="Rebuild preprint/erdos_straus_preprint.pdf with pdflatex+bibtex")
    ap.add_argument("--full-lean", action="store_true", help="Also build & replay the 85-theorem Mathlib 4 library + 21-theorem StatementAudit via leanchecker")
    ap.add_argument("--full-lean-only", action="store_true", help="Run ONLY Lean source scan + full Mathlib 4 build, all-declaration axiom audit, and leanchecker kernel replay (for parallel CI)")
    ap.add_argument("--skip-c", action="store_true", help="Skip C compilation check")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 native checker checks")
    args = ap.parse_args()

    t_start = time.perf_counter()
    results: list[tuple[str, str, str]] = []
    print(f"=== Erdos-Straus 10^19 / 10^20 / 10^21 Reproducibility Check ({REPO_ROOT}) ===", flush=True)

    run_full_lean = args.full_lean or args.full_lean_only
    lake = find_lake()
    lean_env: dict[str, str] | None = None
    if lake is not None:
        lean_env = os.environ.copy()
        lean_env["PATH"] = str(lake.parent) + os.pathsep + lean_env.get("PATH", "")

    # 0. Lean source forbidden-token scan (runs unless --skip-lean)
    if not args.skip_lean:
        ok_scan, msg_scan = scan_lean_sources()
        record(results, "lean_source_scan", "PASS" if ok_scan else "FAIL", msg_scan)

    checker_exe: Path | None = None
    if not args.full_lean_only:
        # 1. Zero-dependency Python spot-check
        proc = run_cmd([sys.executable, str(PREPRINT_DIR / "verify_1e19_sample.py"), "--samples", "200", "--seed", "2026"], REPO_ROOT)
        if proc.returncode == 0 and ("PASS" in proc.stdout or "OK" in proc.stdout):
            last_line = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()][-1]
            record(results, "sample_verify_1e19", "PASS", last_line)
        else:
            record(results, "sample_verify_1e19", "FAIL", (proc.stdout + proc.stderr).strip()[-300:])

        # 2–5. Lean 4 native verified checker
        if args.skip_lean:
            record(results, "lean_verified_checker", "SKIP", "skipped via --skip-lean")
        else:
            if lake is not None:
                bp = run_cmd([str(lake), "build", "es_verified_checker", "VerifiedChecker.AuditAxioms"], CHECKER_DIR, env=lean_env)
                b_out = (bp.stdout + bp.stderr).strip()
                if bp.returncode != 0 or "declaration uses 'sorry'" in b_out:
                    record(results, "lean_checker_build", "FAIL", b_out[-300:])
                else:
                    checker_exe = find_checker_exe()
                    record(results, "lean_checker_build", "PASS", f"lake build OK ({checker_exe})")

                    # 2b. #print axioms (11/11) + Lean.collectAxioms across all declarations
                    ap_res = run_cmd([str(lake), "env", "lean", "VerifiedChecker/AuditAxioms.lean"], CHECKER_DIR, env=lean_env)
                    ap_out = (ap_res.stdout + ap_res.stderr).strip()
                    if ap_res.returncode != 0:
                        record(results, "lean_checker_axiom_audit", "FAIL", f"AuditAxioms.lean rc={ap_res.returncode} | {ap_out[-260:]}")
                    else:
                        ok_pa, msg_pa = verify_print_axioms_output(ap_out, 11)
                        if not ok_pa:
                            record(results, "lean_checker_axiom_audit", "FAIL", msg_pa)
                        else:
                            ok_ad, msg_ad = run_all_decls_axiom_audit(
                                lake,
                                CHECKER_DIR,
                                ["VerifiedChecker.Kernel", "VerifiedChecker.AuditAxioms", "Main"],
                                lean_env,
                            )
                            record(results, "lean_checker_axiom_audit", "PASS" if ok_ad else "FAIL", f"{msg_pa}; {msg_ad}")

                    # 2c. Built-in leanchecker kernel replay
                    lc_res = run_cmd(
                        [str(lake), "env", "leanchecker", "VerifiedChecker.Kernel", "VerifiedChecker.AuditAxioms", "Main"],
                        CHECKER_DIR,
                        env=lean_env,
                    )
                    if lc_res.returncode == 0:
                        record(
                            results,
                            "lean_checker_kernel_replay",
                            "PASS",
                            "leanchecker kernel replay OK: VerifiedChecker.Kernel, VerifiedChecker.AuditAxioms, Main",
                        )
                    else:
                        record(results, "lean_checker_kernel_replay", "FAIL", (lc_res.stdout + lc_res.stderr).strip()[-300:])
            else:
                checker_exe = find_checker_exe()
                if not args.full_lean_only and checker_exe is not None:
                    record(results, "lean_checker_build", "PASS", f"using prebuilt {checker_exe} (lake not found)")
                else:
                    record(results, "lean_checker_build", "SKIP", "lake not installed and no prebuilt checker binary found")

    if not args.full_lean_only and checker_exe is not None:
        cert_tsv = DATA_DIR / "audit_composite_certs.tsv"
        cp = run_cmd([str(checker_exe), "--certs", str(cert_tsv)], REPO_ROOT)
        out_txt = (cp.stdout + cp.stderr).strip()
        if cp.returncode == 0 and ("9859/9859" in out_txt or "9859 / 9859" in out_txt or re.search(r"9859\b", out_txt)):
            summary_ln = [ln.strip() for ln in out_txt.splitlines() if ln.strip()][-1]
            record(results, "lean_certs_9859", "PASS", summary_ln)
        else:
            record(results, "lean_certs_9859", "FAIL", f"rc={cp.returncode} | {out_txt[-260:]}")

        # Negative tamper sanity tests
        with tempfile.TemporaryDirectory(prefix="es_tamper_") as td:
            td_p = Path(td)
            # Tamper 1 cert row (rem -> rem+1)
            cert_lines = cert_tsv.read_text(encoding="utf-8").splitlines()
            hdr_c, row_c = cert_lines[0], cert_lines[1].split("\t")
            row_c[1] = str(int(row_c[1]) + 1)
            bad_cert = td_p / "bad_cert.tsv"
            bad_cert.write_text(hdr_c + "\n" + "\t".join(row_c) + "\n", encoding="utf-8")
            tc = run_cmd([str(checker_exe), "--certs", str(bad_cert)], REPO_ROOT)

            # Tamper 1 vacuous cert row (rem -> d, must be rejected by 0 < d && rem < d guard)
            row_v = cert_lines[1].split("\t")
            row_v[1] = row_v[0]
            vac_cert = td_p / "vacuous_cert.tsv"
            vac_cert.write_text(hdr_c + "\n" + "\t".join(row_v) + "\n", encoding="utf-8")
            tv = run_cmd([str(checker_exe), "--certs", str(vac_cert)], REPO_ROOT)

            # Tamper 1 witness row (d -> d-1)
            wit_src = DATA_DIR / "s18_g9_31_1e19_s01_wits.tsv"
            if wit_src.exists():
                w_lines = wit_src.read_text(encoding="utf-8").splitlines()
                hdr_w, row_w = w_lines[0], w_lines[1].split("\t")
                row_w[6] = str(max(1, int(row_w[6]) - 1))
                bad_wit = td_p / "bad_wits.tsv"
                bad_wit.write_text(hdr_w + "\n" + "\t".join(row_w) + "\n", encoding="utf-8")
                tw = run_cmd([str(checker_exe), "--witnesses-dir", str(td_p)], REPO_ROOT)
                wit_rejected = tw.returncode != 0
            else:
                wit_rejected = None

            if tc.returncode != 0 and tv.returncode != 0 and (wit_rejected is True or wit_rejected is None):
                record(results, "lean_negative_tamper", "PASS", f"bad_cert rc={tc.returncode}, vacuous_cert rc={tv.returncode}, bad_wit_rejected={wit_rejected}")
            else:
                record(results, "lean_negative_tamper", "FAIL", f"bad_cert rc={tc.returncode}, vacuous_cert rc={tv.returncode}, bad_wit_rejected={wit_rejected}")

        # Full 522,782 witness verification
        if args.witnesses_archive:
            arc = Path(args.witnesses_archive)
            if not arc.exists():
                record(results, "lean_witnesses_522782", "FAIL", f"archive not found: {arc}")
            else:
                sha = hashlib.sha256(arc.read_bytes()).hexdigest()
                with tempfile.TemporaryDirectory(prefix="es_wits_") as td:
                    td_p = Path(td)
                    with tarfile.open(arc, "r:gz") as tf:
                        if hasattr(tarfile, "data_filter"):
                            tf.extractall(td_p, filter="data")
                        else:
                            root_resolved = td_p.resolve()
                            safe_members = []
                            for m in tf.getmembers():
                                if m.issym() or m.islnk() or not (m.isfile() or m.isdir()):
                                    raise ValueError(f"Unsafe tar member type rejected: {m.name!r}")
                                dest = (root_resolved / m.name).resolve()
                                if dest != root_resolved and root_resolved not in dest.parents:
                                    raise ValueError(f"Unsafe tar member path rejected: {m.name!r}")
                                safe_members.append(m)
                            tf.extractall(td_p, members=safe_members)
                    wp = run_cmd([str(checker_exe), "--witnesses-dir", str(td_p)], REPO_ROOT)
                    w_out = (wp.stdout + wp.stderr).strip()
                    if wp.returncode == 0 and "522782" in w_out:
                        last_w = [ln.strip() for ln in w_out.splitlines() if ln.strip()][-1]
                        record(results, "lean_witnesses_522782", "PASS", f"{last_w} | archive sha256={sha[:16]}")
                    else:
                        record(results, "lean_witnesses_522782", "FAIL", f"rc={wp.returncode} | {w_out[-260:]}")
        else:
            wdir = Path(args.witnesses_dir) if args.witnesses_dir else DEFAULT_WITNESS_DIR
            if wdir.is_dir():
                wp = run_cmd([str(checker_exe), "--witnesses-dir", str(wdir)], REPO_ROOT)
                w_out = (wp.stdout + wp.stderr).strip()
                if wp.returncode == 0 and "522782" in w_out:
                    last_w = [ln.strip() for ln in w_out.splitlines() if ln.strip()][-1]
                    record(results, "lean_witnesses_522782", "PASS", last_w)
                else:
                    record(results, "lean_witnesses_522782", "FAIL", f"rc={wp.returncode} | {w_out[-260:]}")
            else:
                record(
                    results,
                    "lean_witnesses_522782",
                    "SKIP",
                    "full 200 TSV shards not present locally; pass --witnesses-archive witnesses_1e19_g9_m31_522782.tar.gz",
                )

        # Stage 25C prime-filter certificates (q <= 16,000, 69,860 certs):
        # use cached local TSV when present, otherwise generate in a temp dir via gcc so CI verifies too.
        pfilt_tsv = REPO_ROOT / "archive_runtime" / "audit_prime_filters_16000_certs.tsv"
        if pfilt_tsv.is_file():
            pfp = run_cmd([str(checker_exe), "--certs", str(pfilt_tsv)], REPO_ROOT)
            pf_out = (pfp.stdout + pfp.stderr).strip()
            if pfp.returncode == 0 and re.search(r'"passed":69860,"failed":0', pf_out):
                pf_ln = [ln.strip() for ln in pf_out.splitlines() if ln.strip()][-1]
                record(results, "lean_prime_certs_69860", "PASS", pf_ln)
            else:
                record(results, "lean_prime_certs_69860", "FAIL", f"rc={pfp.returncode} | {pf_out[-260:]}")
        else:
            gcc_pf = find_gcc()
            if gcc_pf is None:
                record(results, "lean_prime_certs_69860", "SKIP", "no cached TSV and gcc not found to regenerate")
            else:
                exe_sfx = ".exe" if os.name == "nt" else ""
                with tempfile.TemporaryDirectory(prefix="es_p16k_") as td:
                    td_p = Path(td)
                    gen_bin = td_p / f"audit_composite_kills{exe_sfx}"
                    gen_tsv = td_p / "p16k.tsv"
                    cr = run_cmd(
                        [str(gcc_pf), "-O3", "-Wall", "-Wextra", "-pthread", str(SRC_C_DIR / "audit_composite_kills.c"), "-o", str(gen_bin), "-lm"],
                        SRC_C_DIR,
                    )
                    if cr.returncode != 0:
                        record(results, "lean_prime_certs_69860", "FAIL", f"compile failed: {(cr.stdout + cr.stderr).strip()[-240:]}")
                    else:
                        gr = run_cmd([str(gen_bin), "--primes-up-to", "16000", str(gen_tsv)], td_p)
                        if gr.returncode != 0:
                            record(results, "lean_prime_certs_69860", "FAIL", f"gen failed: {(gr.stdout + gr.stderr).strip()[-240:]}")
                        else:
                            pfp = run_cmd([str(checker_exe), "--certs", str(gen_tsv)], REPO_ROOT)
                            pf_out = (pfp.stdout + pfp.stderr).strip()
                            if pfp.returncode == 0 and re.search(r'"passed":69860,"failed":0', pf_out):
                                pf_ln = [ln.strip() for ln in pf_out.splitlines() if ln.strip()][-1]
                                record(results, "lean_prime_certs_69860", "PASS", f"{pf_ln} (generated on-the-fly)")
                            else:
                                record(results, "lean_prime_certs_69860", "FAIL", f"rc={pfp.returncode} | {pf_out[-260:]}")

        # Exhaustive 50M composite wheel certificates (G_8->G_9->G_10, 1,101 divisors) when present locally
        w50_tsv = REPO_ROOT / "archive_runtime" / "audit_all_wheels_50m_certs.tsv"
        if w50_tsv.is_file():
            wp50 = run_cmd([str(checker_exe), "--certs", str(w50_tsv)], REPO_ROOT)
            w50_out = (wp50.stdout + wp50.stderr).strip()
            if wp50.returncode == 0 and re.search(r'"distinct_d":1101,"passed":1422570,"failed":0', w50_out):
                w50_ln = [ln.strip() for ln in w50_out.splitlines() if ln.strip()][-1]
                record(results, "lean_all_wheels_50m_certs", "PASS", w50_ln)
            else:
                record(results, "lean_all_wheels_50m_certs", "FAIL", f"rc={wp50.returncode} | {w50_out[-260:]}")

    if not args.full_lean_only:
        # 5b. Lightweight v2.0.0 data & Lean receipt internal consistency check (stdlib JSON)
        try:
            r24 = json.loads((DATA_DIR / "stage24_1e20_three_way_reconciliation.json").read_text(encoding="utf-8"))
            r25 = json.loads((DATA_DIR / "stage25_1e21_full_summary.json").read_text(encoding="utf-8"))
            r25_dc = json.loads((DATA_DIR / "stage25_1e21_doublecheck_g10_31_47_summary.json").read_text(encoding="utf-8"))
            r25_rec = json.loads((DATA_DIR / "stage25_1e21_two_wheel_reconciliation.json").read_text(encoding="utf-8"))
            r25w50 = json.loads((DATA_DIR / "stage25_all_wheels_50m_cert_audit.json").read_text(encoding="utf-8"))
            r25c = json.loads((DATA_DIR / "stage25_prime_filters_16000_cert_audit.json").read_text(encoding="utf-8"))
            r25d = json.loads((DATA_DIR / "stage25d_independent_microslice_audit.json").read_text(encoding="utf-8"))
            r26 = json.loads((DATA_DIR / "stage26_kneser_crt_titans_model.json").read_text(encoding="utf-8"))
            rl4 = json.loads((REPO_ROOT / "lean4" / "lean4_receipt.json").read_text(encoding="utf-8"))
            assert r24["all_checks_passed"] is True
            assert int(r24["three_way_invariants"]["squares_skipped"]) == 932912177
            assert int(r25["shards_completed"]) == 200 and int(r25["unresolved"]) == 0
            assert int(r25["squares_skipped"]) == 3072347109 and int(r25["primes_solved"]) == 1629091
            assert int(r25["lean_final_audit"]["failed"]) == 0 and int(r25["lean_final_audit"]["passed"]) == 1629091
            assert int(r25_dc["shards_completed"]) == 200 and int(r25_dc["unresolved"]) == 0
            assert int(r25_dc["squares_skipped"]) == 3072347109 and int(r25_dc["primes_solved"]) == 1473504
            assert int(r25_dc["lean_final_audit"]["failed"]) == 0 and int(r25_dc["lean_final_audit"]["passed"]) == 1473504
            assert r25_rec["reconciled"] is True and int(r25_rec["cross_check"]["squares_diff"]) == 0
            assert int(r25_rec["combined_witnesses_lean_passed"]) == 3102595
            assert int(r25w50["distinct_d"]) == 1101 and int(r25w50["lean_checker_output"]["failed"]) == 0
            assert int(r25w50["lean_checker_output"]["passed"]) == 1422570
            assert int(r25c["lean_checker_output"]["passed"]) == 69860 and int(r25c["lean_checker_output"]["failed"]) == 0
            assert r25d["passed"] is True
            for wk in ("g10_47_71", "g10_31_47"):
                assert int(r25d["per_wheel_totals"][wk]["unexplained_missed"]) == 0
            assert "part_c_zero_param_crt_model" in r26
            assert rl4["passed"] is True and int(rl4["trials"]) == 85 and int(rl4["statement_audit_theorems"]) == 21
            record(
                results,
                "v2_data_receipts",
                "PASS",
                "Stage 24 3-way (932,912,177 sq), Stage 25 dual-wheel 10^21 (3,072,347,109 sq diff=0, 3,102,595 wits), "
                "50M wheels (1,101d/1,422,570 certs), 16k prime certs (69,860), Stage 25D (2 wheels 0 missed), Stage 26 CRT JSON, Lean 4 (85/85+21/21) OK",
            )
        except Exception as exc:
            record(results, "v2_data_receipts", "FAIL", str(exc))

    # 5c. Full Mathlib 4 library (85 theorems) + StatementAudit (21 theorems) + leanchecker kernel replay
    if run_full_lean:
        if lake is None:
            record(results, "lean_mathlib_build", "FAIL", "lake not installed (required for --full-lean / --full-lean-only)")
        else:
            lemmas_olean = LEAN4_DIR / ".lake" / "build" / "lib" / "lean" / "erdos_straus_lemmas.olean"
            cache_ok = True
            if lemmas_olean.exists():
                record(results, "lean_mathlib_cache", "PASS", "cached .olean present")
            else:
                cr = run_cmd([str(lake), "exe", "cache", "get"], LEAN4_DIR, env=lean_env)
                if cr.returncode == 0:
                    record(results, "lean_mathlib_cache", "PASS", "lake exe cache get OK")
                else:
                    cache_ok = False
                    record(results, "lean_mathlib_cache", "FAIL", (cr.stdout + cr.stderr).strip()[-300:])

            if cache_ok:
                mb = run_cmd([str(lake), "build", "erdos_straus_lemmas", "StatementAudit"], LEAN4_DIR, env=lean_env)
                mb_out = (mb.stdout + mb.stderr).strip()
                if mb.returncode != 0 or "declaration uses 'sorry'" in mb_out:
                    record(results, "lean_mathlib_build", "FAIL", mb_out[-300:])
                else:
                    record(results, "lean_mathlib_build", "PASS", "lake build OK: erdos_straus_lemmas, StatementAudit")

                    sa = run_cmd([str(lake), "env", "lean", "StatementAudit.lean"], LEAN4_DIR, env=lean_env)
                    sa_out = (sa.stdout + sa.stderr).strip()
                    if sa.returncode != 0:
                        record(results, "lean_mathlib_axiom_audit", "FAIL", f"StatementAudit.lean rc={sa.returncode} | {sa_out[-260:]}")
                    else:
                        ok_sa, msg_sa = verify_print_axioms_output(sa_out, 21)
                        if not ok_sa:
                            record(results, "lean_mathlib_axiom_audit", "FAIL", msg_sa)
                        else:
                            ok_mad, msg_mad = run_all_decls_axiom_audit(
                                lake,
                                LEAN4_DIR,
                                ["erdos_straus_lemmas", "StatementAudit"],
                                lean_env,
                            )
                            record(results, "lean_mathlib_axiom_audit", "PASS" if ok_mad else "FAIL", f"{msg_sa}; {msg_mad}")

                    replay_errs: list[str] = []
                    for mod in ("erdos_straus_lemmas", "StatementAudit"):
                        mlc = run_cmd([str(lake), "env", "leanchecker", mod], LEAN4_DIR, env=lean_env)
                        if mlc.returncode != 0:
                            out = (mlc.stdout + mlc.stderr).strip()[-240:]
                            replay_errs.append(f"{mod} rc={mlc.returncode}" + (f": {out}" if out else ""))
                    if not replay_errs:
                        record(
                            results,
                            "lean_mathlib_kernel_replay",
                            "PASS",
                            "leanchecker kernel replay OK (sequential): erdos_straus_lemmas, StatementAudit",
                        )
                    else:
                        record(results, "lean_mathlib_kernel_replay", "FAIL", " | ".join(replay_errs))

    # 6. Cross-platform C compilation check (all 11 Makefile targets + stage18 -ftrapv -Werror = 12 builds)
    if args.full_lean_only or args.skip_c:
        if not args.full_lean_only:
            record(results, "c_cross_platform_build", "SKIP", "skipped via --skip-c")
    else:
        gcc = find_gcc()
        if gcc is None:
            record(results, "c_cross_platform_build", "SKIP", "gcc/cc not found on PATH")
        else:
            exe_sfx = ".exe" if os.name == "nt" else ""
            c_targets = [
                ("stage14_g8_1e18_engine.c", ["-O3", "-Wall", "-Wextra", "-pthread"], ["-lm"]),
                ("build_g9_wheel.c", ["-O3", "-Wall", "-Wextra", "-pthread"], ["-lm"]),
                ("stage15_g9_1e19_engine.c", ["-O3", "-Wall", "-Wextra", "-pthread"], ["-lm"]),
                ("stage18_hardened_1e19_engine.c", ["-O3", "-Wall", "-Wextra", "-pthread"], ["-lm"]),
                ("stage18_hardened_1e19_engine.c", ["-O3", "-ftrapv", "-Wall", "-Wextra", "-Werror", "-pthread"], ["-lm"]),
                ("audit_composite_kills.c", ["-O3", "-Wall", "-Wextra", "-pthread"], ["-lm"]),
                ("stage21_g10_1e20_engine.c", ["-O3", "-Wall", "-Wextra", "-pthread"], ["-lm"]),
                ("stage22_additive_crossover.c", ["-O3", "-Wall", "-Wextra", "-pthread"], ["-lm"]),
                ("stage23_g10_doublecheck_engine.c", ["-O3", "-Wall", "-Wextra", "-pthread"], ["-lm"]),
                ("stage26_kneser_stabilizer.c", ["-O3", "-Wall", "-Wextra", "-Werror", "-pthread"], ["-lm"]),
                ("stage27_dahan_search_depth.c", ["-O3", "-Wall", "-Wextra", "-Werror", "-pthread"], ["-lm"]),
                ("stage28_bradford_1e9.c", ["-O3", "-Wall", "-Wextra", "-Werror", "-pthread"], ["-lm"]),
            ]
            ok_c = True
            err_msg = ""
            with tempfile.TemporaryDirectory(prefix="es_cbuild_") as td:
                td_p = Path(td)
                for idx, (src_name, flags, ldflags) in enumerate(c_targets):
                    out_bin = td_p / f"t{idx}{exe_sfx}"
                    cmd = [str(gcc), *flags, str(SRC_C_DIR / src_name), "-o", str(out_bin), *ldflags]
                    res = run_cmd(cmd, SRC_C_DIR)
                    if res.returncode != 0:
                        ok_c = False
                        err_msg = f"{src_name} {' '.join(flags)} failed: {(res.stdout + res.stderr).strip()[-240:]}"
                        break
            if ok_c:
                record(results, "c_cross_platform_build", "PASS", f"{len(c_targets)}/{len(c_targets)} builds OK (incl. stage18 -ftrapv -Werror, stage21-23) using {gcc.name}")
            else:
                record(results, "c_cross_platform_build", "FAIL", err_msg)

        # 6b. CUDA v4 host syntax check + CPU-emulation self-test
        gpp = find_gpp()
        cuda_src = SRC_CUDA_DIR / "stage24_l4_cuda_v4.cu"
        if gpp is None:
            record(results, "cuda_v4_check", "SKIP", "g++/c++ not found on PATH")
        elif not cuda_src.is_file():
            record(results, "cuda_v4_check", "FAIL", f"missing {cuda_src}")
        else:
            exe_sfx = ".exe" if os.name == "nt" else ""
            with tempfile.TemporaryDirectory(prefix="es_cudav4_") as td:
                td_p = Path(td)
                # Syntax-only check (ignores CUDA #pragma unroll warnings under g++)
                syn_obj = td_p / "stage24_syn.o"
                sr = run_cmd(
                    [str(gpp), "-x", "c++", "-std=c++17", "-O2", "-DSTAGE24_CUDA_SYNTAX_CHECK", "-Wall", "-Wextra", "-Wno-unknown-pragmas", "-Werror", "-c", str(cuda_src), "-o", str(syn_obj)],
                    SRC_CUDA_DIR,
                )
                if sr.returncode != 0:
                    record(results, "cuda_v4_check", "FAIL", f"syntax check failed: {(sr.stdout + sr.stderr).strip()[-240:]}")
                else:
                    emu_bin = td_p / f"stage24_emu{exe_sfx}"
                    er = run_cmd(
                        [str(gpp), "-x", "c++", "-std=c++17", "-O2", "-DSTAGE24_CPU_EMULATE", "-Wall", "-Wextra", "-Werror", "-pthread", str(cuda_src), "-o", str(emu_bin), "-lm"],
                        SRC_CUDA_DIR,
                    )
                    if er.returncode != 0:
                        record(results, "cuda_v4_check", "FAIL", f"cpu emulate build failed: {(er.stdout + er.stderr).strip()[-240:]}")
                    else:
                        tr = run_cmd([str(emu_bin), "--self-test"], td_p)
                        if tr.returncode == 0:
                            last_ln = [ln.strip() for ln in (tr.stdout + tr.stderr).splitlines() if ln.strip()][-1]
                            record(results, "cuda_v4_check", "PASS", f"2/2 builds + --self-test OK ({last_ln}) using {gpp.name}")
                        else:
                            record(results, "cuda_v4_check", "FAIL", f"--self-test rc={tr.returncode}: {(tr.stdout + tr.stderr).strip()[-240:]}")

    # 7. Optional figures / PDF rebuild
    if args.figures:
        fp = run_cmd([sys.executable, str(PREPRINT_DIR / "generate_figures.py")], REPO_ROOT)
        if fp.returncode == 0:
            record(results, "preprint_figures", "PASS", fp.stdout.strip().splitlines()[-1])
        else:
            record(results, "preprint_figures", "FAIL", (fp.stdout + fp.stderr).strip()[-260:])

    if args.pdf:
        pdflatex = shutil.which("pdflatex")
        bibtex = shutil.which("bibtex")
        if not (pdflatex and bibtex):
            record(results, "preprint_pdf", "SKIP", "pdflatex/bibtex not found on PATH")
        else:
            ok_pdf = True
            msg_pdf = "rebuilt erdos_straus_preprint.pdf"
            for cmd in (
                [pdflatex, "-interaction=nonstopmode", "erdos_straus_preprint.tex"],
                [bibtex, "erdos_straus_preprint"],
                [pdflatex, "-interaction=nonstopmode", "erdos_straus_preprint.tex"],
                [pdflatex, "-interaction=nonstopmode", "erdos_straus_preprint.tex"],
            ):
                pr = run_cmd(cmd, PREPRINT_DIR)
                if pr.returncode != 0:
                    ok_pdf = False
                    msg_pdf = f"{cmd[0]} failed: {(pr.stdout + pr.stderr).strip()[-240:]}"
                    break
            record(results, "preprint_pdf", "PASS" if ok_pdf else "FAIL", msg_pdf)

        xelatex = shutil.which("xelatex")
        zh_tex = PREPRINT_DIR / "erdos_straus_preprint_zh.tex"
        if not (xelatex and bibtex and zh_tex.exists()):
            record(results, "preprint_pdf_zh", "SKIP", "xelatex/bibtex or erdos_straus_preprint_zh.tex not found")
        else:
            ok_zh = True
            msg_zh = "rebuilt erdos_straus_preprint_zh.pdf"
            for cmd in (
                [xelatex, "-interaction=nonstopmode", "erdos_straus_preprint_zh.tex"],
                [bibtex, "erdos_straus_preprint_zh"],
                [xelatex, "-interaction=nonstopmode", "erdos_straus_preprint_zh.tex"],
                [xelatex, "-interaction=nonstopmode", "erdos_straus_preprint_zh.tex"],
            ):
                pr = run_cmd(cmd, PREPRINT_DIR)
                if pr.returncode != 0:
                    ok_zh = False
                    msg_zh = f"{cmd[0]} failed: {(pr.stdout + pr.stderr).strip()[-240:]}"
                    break
            record(results, "preprint_pdf_zh", "PASS" if ok_zh else "FAIL", msg_zh)

    n_pass = sum(1 for _, s, _ in results if s == "PASS")
    n_skip = sum(1 for _, s, _ in results if s == "SKIP")
    n_fail = sum(1 for _, s, _ in results if s == "FAIL")
    elapsed = time.perf_counter() - t_start
    print(f"=== Summary: PASS={n_pass}  SKIP={n_skip}  FAIL={n_fail}  ({elapsed:.2f} s) ===")
    raise SystemExit(1 if n_fail > 0 else 0)


if __name__ == "__main__":
    main()
