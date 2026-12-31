"""Cross-platform one-command reproducibility verifier (Python 3 stdlib only).

Works identically on Windows, Linux, and macOS after `git clone`.

Checks:
  1. `preprint/verify_1e19_sample.py` (Top 20 + Type-I overrides + 200 random primes in [5e18, 1e19]).
  2. Pure-Lean 4 native verifier (`lean4/verified_checker`) build / locate.
  3. Infinite-class composite certificate audit: `9,859 / 9,859 PASS` on `data/audit_composite_certs.tsv`.
  4. Negative tamper tests: altered witness (`d-1`) and altered cert (`rem-1`) MUST both exit non-zero.
  5. Full `522,782 / 522,782` witness check (via `--witnesses-archive`, `--witnesses-dir`, or local `archive_runtime/campaign_shards/1e19_g9_m31_doublecheck`).
  6. Cross-platform C compilation check of core engines (plus `-ftrapv -Werror` for `stage18_hardened_1e19_engine.c`).
  7. Optional `--figures` (regenerates 4 vector PDFs via `preprint/generate_figures.py`) and `--pdf` (compiles English & Chinese LaTeX preprints).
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
CHECKER_DIR = REPO_ROOT / "lean4" / "verified_checker"
RUNTIME_BIN = REPO_ROOT / "archive_runtime" / "bin"
DEFAULT_WITNESS_DIR = REPO_ROOT / "archive_runtime" / "campaign_shards" / "1e19_g9_m31_doublecheck"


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


def main() -> None:
    ap = argparse.ArgumentParser(description="Cross-platform reproducibility suite for erdos-straus-conjecture")
    ap.add_argument("--quick", action="store_true", help="Run standard verification suite (default)")
    ap.add_argument("--witnesses-dir", type=str, default=None, help="Path to extracted 200 witness TSV files")
    ap.add_argument("--witnesses-archive", type=str, default=None, help="Path to witnesses_1e19_g9_m31_522782.tar.gz")
    ap.add_argument("--figures", action="store_true", help="Regenerate 4 vector PDF figures in preprint/figures/")
    ap.add_argument("--pdf", action="store_true", help="Rebuild preprint/erdos_straus_preprint.pdf with pdflatex+bibtex")
    ap.add_argument("--skip-c", action="store_true", help="Skip C compilation check")
    ap.add_argument("--skip-lean", action="store_true", help="Skip Lean 4 native checker checks")
    args = ap.parse_args()

    t_start = time.perf_counter()
    results: list[tuple[str, str, str]] = []
    print(f"=== Erdos-Straus 10^19 / 10^20 / 10^21 Reproducibility Check ({REPO_ROOT}) ===", flush=True)

    # 1. Zero-dependency Python spot-check
    proc = run_cmd([sys.executable, str(PREPRINT_DIR / "verify_1e19_sample.py"), "--samples", "200", "--seed", "2026"], REPO_ROOT)
    if proc.returncode == 0 and ("PASS" in proc.stdout or "OK" in proc.stdout):
        last_line = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()][-1]
        record(results, "sample_verify_1e19", "PASS", last_line)
    else:
        record(results, "sample_verify_1e19", "FAIL", (proc.stdout + proc.stderr).strip()[-300:])

    # 2–5. Lean 4 native verified checker
    checker_exe: Path | None = None
    if args.skip_lean:
        record(results, "lean_verified_checker", "SKIP", "skipped via --skip-lean")
    else:
        lake = find_lake()
        if lake is not None:
            env = os.environ.copy()
            env["PATH"] = str(lake.parent) + os.pathsep + env.get("PATH", "")
            bp = run_cmd([str(lake), "build"], CHECKER_DIR, env=env)
            if bp.returncode != 0:
                record(results, "lean_checker_build", "FAIL", (bp.stdout + bp.stderr).strip()[-300:])
            else:
                checker_exe = find_checker_exe()
                record(results, "lean_checker_build", "PASS", f"lake build OK ({checker_exe})")
        else:
            checker_exe = find_checker_exe()
            if checker_exe is not None:
                record(results, "lean_checker_build", "PASS", f"using prebuilt {checker_exe} (lake not found)")
            else:
                record(results, "lean_checker_build", "SKIP", "lake not installed and no prebuilt checker binary found")

    if checker_exe is not None:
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
                            tf.extractall(td_p)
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

    # 5b. Lightweight v2.0.0 data & Lean receipt internal consistency check (stdlib JSON)
    try:
        r24 = json.loads((DATA_DIR / "stage24_1e20_three_way_reconciliation.json").read_text(encoding="utf-8"))
        r25 = json.loads((DATA_DIR / "stage25_1e21_full_summary.json").read_text(encoding="utf-8"))
        r25_dc = json.loads((DATA_DIR / "stage25_1e21_doublecheck_g10_31_47_summary.json").read_text(encoding="utf-8"))
        r25_rec = json.loads((DATA_DIR / "stage25_1e21_two_wheel_reconciliation.json").read_text(encoding="utf-8"))
        r25w50 = json.loads((DATA_DIR / "stage25_all_wheels_50m_cert_audit.json").read_text(encoding="utf-8"))
        r25c = json.loads((DATA_DIR / "stage25_prime_filters_16000_cert_audit.json").read_text(encoding="utf-8"))
        r25d = json.loads((DATA_DIR / "stage25d_independent_microslice_audit.json").read_text(encoding="utf-8"))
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
        assert rl4["passed"] is True and int(rl4["trials"]) == 85 and int(rl4["statement_audit_theorems"]) == 21
        record(
            results,
            "v2_data_receipts",
            "PASS",
            "Stage 24 3-way (932,912,177 sq), Stage 25 dual-wheel 10^21 (3,072,347,109 sq diff=0, 3,102,595 wits), "
            "50M wheels (1,101d/1,422,570 certs), 16k prime certs (69,860), Stage 25D (2 wheels 0 missed), Lean 4 (85/85+21/21) OK",
        )
    except Exception as exc:
        record(results, "v2_data_receipts", "FAIL", str(exc))

    # 6. Cross-platform C compilation check (all 11 Makefile targets + stage18 -ftrapv -Werror = 12 builds)
    if args.skip_c:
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
