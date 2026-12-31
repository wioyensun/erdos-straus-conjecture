#!/usr/bin/env python3
"""Stage 25C: Export & Lean 4 Certify ALL Stage A/B Prime Filters S_q (5 <= q <= 16,000).

1. Runs `audit_composite_kills.exe --primes-up-to 16000` to emit one generating
   Salez-7 certificate per unique non-zero killed residue class across all 1,860
   primes 5 <= q <= 16,000.
2. Verifies exact parity `({0} | emitted_rems) == set(filter["res"])` for all 301
   primes q <= 2,000 against `data/stage12_salez7_filters.json`.
3. Verifies zero non-zero quadratic residues appear in any S_q for all 1,860 primes
   5 <= q <= 16,000 (proving squares r^2 are killed ONLY when q | r).
4. Audits 100% of emitted certificates through the pure-`Init` Lean 4 native
   checker (`es_verified_checker.exe --certs`) and asserts `failed == 0`.
5. Saves `data/stage25_prime_filters_16000_cert_audit.json`.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import time
from collections import defaultdict
from pathlib import Path
from typing import Any

from es_paths import REPO_ROOT, resolve_exe

MAX_Q = 16000
EXPECTED_PRIMES = 1860


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> None:
    t0 = time.perf_counter()
    script_dir = Path(__file__).resolve().parent
    exporter_exe = resolve_exe("audit_composite_kills", script_dir=script_dir)
    lean_exe = resolve_exe("es_verified_checker", script_dir=script_dir)
    cert_tsv = REPO_ROOT / "archive_runtime" / "audit_prime_filters_16000_certs.tsv"
    s12_path = REPO_ROOT / "data" / "stage12_salez7_filters.json"
    out_json = REPO_ROOT / "data" / "stage25_prime_filters_16000_cert_audit.json"

    print(f"[1/4] Exporting Salez-7 prime filter certs (5 <= q <= {MAX_Q})...", flush=True)
    t_exp0 = time.perf_counter()
    # Run from REPO_ROOT with relative paths (Windows MinGW safety)
    exp_proc = subprocess.run(
        [str(exporter_exe), "--primes-up-to", str(MAX_Q), "archive_runtime/audit_prime_filters_16000_certs.tsv"],
        cwd=REPO_ROOT,
        text=True,
        capture_output=True,
        encoding="utf-8",
        errors="replace",
        check=False,
    )
    if exp_proc.returncode != 0:
        print(exp_proc.stdout, exp_proc.stderr)
        raise SystemExit(f"audit_composite_kills failed with rc={exp_proc.returncode}")
    exp_wall_s = time.perf_counter() - t_exp0
    print(f"      Done in {exp_wall_s:.2f} s: {exp_proc.stdout.strip().splitlines()[-1]}", flush=True)
    # Parse primes with unique_nz=0 directly from exporter stdout
    zero_nz_primes: list[int] = []
    for ln in exp_proc.stdout.splitlines():
        if "unique_nz=" in ln and "d=" in ln:
            toks = ln.replace("|", " ").split()
            d_val = nz_val = None
            for i_t, tk in enumerate(toks):
                if tk.startswith("d="):
                    d_val = int(tk.split("=", 1)[1]) if len(tk) > 2 else int(toks[i_t + 1])
                elif tk.startswith("unique_nz="):
                    nz_val = int(tk.split("=", 1)[1]) if len(tk) > 10 else int(toks[i_t + 1])
            if d_val is not None and nz_val == 0:
                zero_nz_primes.append(d_val)

    print("[2/4] Verifying Stage 12 parity (q <= 2000) & zero non-zero QRs (q <= 16000)...", flush=True)
    by_q: dict[int, set[int]] = defaultdict(set)
    total_rows = 0
    with cert_tsv.open("r", encoding="utf-8") as fh:
        hdr = fh.readline().strip()
        assert hdr == "d\trem\teq\tt\tp1\tp2\tp3\tp4", f"Bad header: {hdr!r}"
        for line in fh:
            line = line.strip()
            if not line:
                continue
            cols = line.split("\t")
            assert len(cols) == 8, f"Bad column count: {line!r}"
            d = int(cols[0])
            rem = int(cols[1])
            assert 0 < rem < d, f"Vacuous/invalid residue: d={d}, rem={rem}"
            assert rem not in by_q[d], f"Duplicate residue ({d}, {rem})"
            by_q[d].add(rem)
            total_rows += 1

    expected_nonzero_primes = EXPECTED_PRIMES - len(zero_nz_primes)
    assert len(by_q) == expected_nonzero_primes, (
        f"Expected {expected_nonzero_primes} primes with non-zero certs "
        f"(total {EXPECTED_PRIMES}, zero_nz={zero_nz_primes}), got {len(by_q)}"
    )
    print(f"      Primes audited: {EXPECTED_PRIMES} | with non-zero certs: {len(by_q)} | zero-nonzero S_q={{0}}: {zero_nz_primes}", flush=True)

    s12_filters = json.loads(s12_path.read_text(encoding="utf-8"))["filters"]
    s12_checked = 0
    for f in s12_filters:
        q = int(f["q"])
        if q <= 2000:
            got = {0} | by_q[q]
            exp = {int(x) for x in f["res"]}
            assert got == exp, f"Parity mismatch vs stage12 at q={q}: got={sorted(got ^ exp)}"
            s12_checked += 1
    assert s12_checked == 301, f"Expected 301 stage12 primes <= 2000, checked {s12_checked}"

    nonzero_qr_hits = 0
    for q, rems in by_q.items():
        half = (q - 1) // 2
        for rem in rems:
            if pow(rem, half, q) == 1:
                nonzero_qr_hits += 1
                print(f"      NON-ZERO QR HIT: q={q}, rem={rem}")
    assert nonzero_qr_hits == 0, f"Found {nonzero_qr_hits} non-zero QRs in S_q!"
    print(f"      Stage 12 parity: {s12_checked}/301 EXACT | Non-zero QRs across {len(by_q)} primes: 0/{total_rows}", flush=True)

    print("[3/4] Running pure-Init Lean 4 native checker (--certs)...", flush=True)
    t_lean0 = time.perf_counter()
    lean_proc = subprocess.run(
        [str(lean_exe), "--certs", str(cert_tsv)],
        text=True,
        capture_output=True,
        encoding="utf-8",
        check=False,
    )
    lean_wall_s = time.perf_counter() - t_lean0
    if lean_proc.returncode != 0:
        print(lean_proc.stdout, lean_proc.stderr)
        raise SystemExit(f"es_verified_checker failed with rc={lean_proc.returncode}")
    lean_res: dict[str, Any] = json.loads(lean_proc.stdout.strip())
    assert int(lean_res["failed"]) == 0, f"Lean cert failures: {lean_res}"
    assert int(lean_res["distinct_d"]) == len(by_q), f"distinct_d mismatch: {lean_res}"
    assert int(lean_res["passed"]) == total_rows, f"passed {lean_res['passed']} != {total_rows}"
    print(
        f"      Lean 4 PASS: {lean_res['passed']:,}/{total_rows:,} certs across "
        f"{lean_res['distinct_d']} primes in {lean_res['elapsed_ms']} ms (failed=0)",
        flush=True,
    )

    print("[4/4] Writing receipt JSON...", flush=True)
    receipt = {
        "schema_version": "1.0",
        "stage": "25C",
        "track": "stage_ab_prime_filters_salez7_cert_audit",
        "q_min": 5,
        "q_max": MAX_Q,
        "distinct_primes_audited": EXPECTED_PRIMES,
        "distinct_primes_with_nonzero_certs": len(by_q),
        "primes_with_singleton_Sq_zero_only": zero_nz_primes,
        "total_nonzero_certs": total_rows,
        "stage12_parity_checked_le_2000": f"{s12_checked}/301",
        "stage12_parity_exact": True,
        "nonzero_qr_residues_in_Sq": nonzero_qr_hits,
        "cert_tsv": "archive_runtime/audit_prime_filters_16000_certs.tsv",
        "cert_tsv_bytes": cert_tsv.stat().st_size,
        "cert_tsv_sha256": sha256_file(cert_tsv),
        "checker_filename": lean_exe.name,
        "checker_sha256": sha256_file(lean_exe),
        "export_wall_s": round(exp_wall_s, 3),
        "lean_wall_s": round(lean_wall_s, 3),
        "total_wall_s": round(time.perf_counter() - t0, 3),
        "lean_checker_output": lean_res,
    }
    out_json.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Saved -> {out_json}", flush=True)


if __name__ == "__main__":
    main()
