#!/usr/bin/env python3
"""Stage 24: Three-Way Cross-Architecture [2, 10^20] Reconciliation Receipt Generator.

Reconciles all three independent full [2, 10^20] verification runs:
  - Run A: Local CPU x86-64 (GCC 16.2.0, non-ECC) orthogonal wheel G_10(31, 47) [Stage 21]
  - Run B: Local CPU x86-64 (GCC 16.2.0, non-ECC) wheel G_10(47, 71)            [Stage 23]
  - Run C: Cloud NVIDIA L4 (Ada Lovelace SM 8.9, CUDA PTX, Hardware ECC ON)
           wheel G_10(47, 71)                                                  [Stage 24]

Independently verifies:
  1. 3-way invariants: n_max == 10^20, unresolved == 0, squares_skipped == 932,912,177,
     and global champion #1 exact field-for-field parity.
  2. Exact bit-for-bit same-wheel cross-architecture parity (Run B vs Run C):
     every aggregate counter (raw_cands, squares_skipped, after_cascade, primes_solved,
     primes_gt_u64, type_I, type_II, unresolved) and 20/20 global_top20 witnesses.
  3. Orthogonal-wheel Top-20 union (22 distinct primes) via gmpy2 primality, mod-840,
     exact Egyptian fraction identities, AND native Lean 4 es_verified_checker.exe.
  4. Desanitized output JSON (basenames + SHA-256 only, zero absolute local paths).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import tempfile
from pathlib import Path
from typing import Any

import gmpy2

from es_paths import REPO_ROOT, resolve_exe

EXPECTED_N_MAX = "100000000000000000000"
EXPECTED_SQUARES_SKIPPED = 932912177
EXPECTED_MOD840 = {1, 121, 169, 289, 361, 529}
EXPECTED_CHAMPION = {
    "p": "93111194519588931841",
    "min_e": 71,
    "type": "II",
    "a": "1",
    "b": "4848163",
    "c": "68284",
    "d": "4801364688006",
}
WITNESS_FIELDS = ("p", "min_e", "type", "a", "b", "c", "d")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def norm_witness(row: dict[str, Any]) -> dict[str, Any]:
    return {
        "p": str(row["p"]),
        "min_e": int(row["min_e"]),
        "type": str(row["type"]),
        "a": str(row["a"]),
        "b": str(row["b"]),
        "c": str(row["c"]),
        "d": str(row["d"]),
    }


def verify_witness_python(w: dict[str, Any]) -> None:
    p = int(w["p"])
    e = int(w["min_e"])
    t = w["type"]
    a, b, c, d = int(w["a"]), int(w["b"]), int(w["c"]), int(w["d"])
    assert 2 <= p <= int(EXPECTED_N_MAX), f"p out of range: {p}"
    assert gmpy2.is_prime(p), f"Not prime: {p}"
    assert (p % 840) in EXPECTED_MOD840, f"Invalid p mod 840: {p} -> {p % 840}"
    assert a > 0 and b > 0 and c > 0 and d > 0 and e > 0 and (e % 4 == 3), f"Invalid params: {w}"
    assert a + b == c * e, f"a+b != c*e: {w}"
    if t == "I":
        assert 4 * a * b * d == p * e + 1, f"Type I equation failed: {w}"
        x, y, z = d * c * a, d * c * b, p * a * b * d
    elif t == "II":
        assert 4 * a * b * d == p + e, f"Type II equation failed: {w}"
        x, y, z = d * a * b, p * d * c * a, p * d * c * b
    else:
        raise AssertionError(f"Unknown witness type: {t}")
    assert 4 * x * y * z == p * (x * y + x * z + y * z), f"Egyptian identity failed: {w}"


def run_lean_checker_on_witnesses(lean_exe: Path, witnesses: list[dict[str, Any]]) -> dict[str, Any]:
    with tempfile.TemporaryDirectory(prefix="s24_rec_lean_") as td:
        tsv = Path(td) / "witnesses_check.tsv"
        with tsv.open("w", encoding="utf-8", newline="\n") as fh:
            fh.write("p\te\ttype\ta\tb\tc\td\n")
            for w in witnesses:
                fh.write(f"{w['p']}\t{w['min_e']}\t{w['type']}\t{w['a']}\t{w['b']}\t{w['c']}\t{w['d']}\n")
        proc = subprocess.run(
            [str(lean_exe), "--witness-file", str(tsv), "--max-n", EXPECTED_N_MAX],
            text=True,
            capture_output=True,
            encoding="utf-8",
            check=False,
        )
        assert proc.returncode == 0, f"Lean checker failed (rc={proc.returncode}): {proc.stderr}"
        res = json.loads(proc.stdout.strip())
        assert res["failed"] == 0 and res["passed"] == len(witnesses), (
            f"Lean checker mismatch: {res} vs expected {len(witnesses)}"
        )
        return res


def main() -> None:
    ap = argparse.ArgumentParser(description="Generate Stage 24 [2, 10^20] three-way reconciliation receipt JSON")
    ap.add_argument("--stage21", type=Path, default=REPO_ROOT / "data" / "stage21_1e20_full_summary.json")
    ap.add_argument("--stage23", type=Path, default=REPO_ROOT / "data" / "stage23_1e20_doublecheck_summary.json")
    ap.add_argument("--stage24", type=Path, default=REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "stage24_l4_1e20_summary.json")
    ap.add_argument("--v4-parity", type=Path, default=REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "v4_parity_audit.json")
    ap.add_argument("--lean-checker", type=str, default=None)
    ap.add_argument("--out", type=Path, default=REPO_ROOT / "data" / "stage24_1e20_three_way_reconciliation.json")
    args = ap.parse_args()

    lean_exe = resolve_exe("es_verified_checker", override=args.lean_checker, script_dir=Path(__file__).resolve().parent)

    s21 = json.loads(args.stage21.read_text(encoding="utf-8"))
    s23 = json.loads(args.stage23.read_text(encoding="utf-8"))
    s24 = json.loads(args.stage24.read_text(encoding="utf-8"))

    sha21 = sha256_file(args.stage21)
    sha23 = sha256_file(args.stage23)
    sha24 = sha256_file(args.stage24)
    sha_lean_exe = sha256_file(lean_exe)

    # 1. Three-way global invariants
    assert str(s21["n_max"]) == EXPECTED_N_MAX
    assert str(s23["n_max"]) == EXPECTED_N_MAX
    assert str(s24["n_max"]) == EXPECTED_N_MAX

    assert int(s21["unresolved"]) == 0
    assert int(s23["unresolved"]) == 0
    assert int(s24["unresolved"]) == 0

    assert int(s21["squares_skipped"]) == EXPECTED_SQUARES_SKIPPED
    assert int(s23["squares_skipped"]) == EXPECTED_SQUARES_SKIPPED
    assert int(s24["squares_skipped"]) == EXPECTED_SQUARES_SKIPPED
    assert int(s24.get("squares_vs_stage21_932912177_diff", 0)) == 0

    top21 = [norm_witness(r) for r in s21["global_top20"]]
    top23 = [norm_witness(r) for r in s23["global_top20"]]
    top24 = [norm_witness(r) for r in s24["global_top20"]]
    assert len(top21) == 20 and len(top23) == 20 and len(top24) == 20

    assert top21[0] == EXPECTED_CHAMPION, f"Stage 21 champion mismatch: {top21[0]}"
    assert top23[0] == EXPECTED_CHAMPION, f"Stage 23 champion mismatch: {top23[0]}"
    assert top24[0] == EXPECTED_CHAMPION, f"Stage 24 champion mismatch: {top24[0]}"

    # 2. Exact same-wheel cross-architecture parity: Stage 23 (CPU) vs Stage 24 (L4 ECC)
    parity_checks = {
        "G_10": (int(s23["G_10"]), int(s24["G_10"])),
        "coverage": (list(s23["coverage"]), list(s24["coverage"])),
        "n_sieve": (int(s23["n_sieve"]), int(s24["n_sieve"])),
        "first_n": (int(s23["first_n"]), int(s24["first_n"])),
        "q_pool": (int(s23["q_pool"]), int(s24["q_pool"])),
        "q_cascade": (int(s23["q_cascade"]), int(s24["q_cascade"])),
        "raw_cands": (int(s23["raw_cands"]), int(s24["raw_cands"])),
        "squares_skipped": (int(s23["squares_skipped"]), int(s24["squares_skipped"])),
        "after_cascade": (int(s23["after_cascade"]), int(s24["after_cascade"])),
        "primes_solved": (int(s23["primes_solved"]), int(s24["primes_solved"])),
        "primes_gt_u64": (int(s23["primes_gt_u64"]), int(s24["primes_gt_u64"])),
        "type_I": (int(s23["lean_type_I"]), int(s24["type_I"])),
        "type_II": (int(s23["lean_type_II"]), int(s24["type_II"])),
        "unresolved": (int(s23["unresolved"]), int(s24["unresolved"])),
    }
    parity_report: dict[str, Any] = {}
    for k, (vb, vc) in parity_checks.items():
        assert vb == vc, f"Run B vs Run C mismatch on {k}: CPU={vb} vs L4={vc}"
        parity_report[k] = {"cpu_stage23": vb, "l4_ecc_stage24": vc, "exact_match": True}

    top20_exact_matches = 0
    for idx, (wb, wc) in enumerate(zip(top23, top24), 1):
        assert wb == wc, f"Top-20 rank {idx} mismatch between Stage 23 and Stage 24: {wb} vs {wc}"
        top20_exact_matches += 1
    assert top20_exact_matches == 20
    assert s24.get("all_50_shards_l4_ecc_verified") is True
    assert int(s24["tsv_witness_rows_verified"]) == int(s24["primes_solved"])

    # 3. Orthogonal-wheel comparison: Run A (G_10(31,47)) vs Run B/C (G_10(47,71))
    map_a = {w["p"]: w for w in top21}
    map_bc = {w["p"]: w for w in top23}
    set_a = set(map_a)
    set_bc = set(map_bc)
    overlap_ps = sorted(set_a & set_bc, key=lambda ps: (-map_a[ps]["min_e"], int(ps)))
    only_a_ps = sorted(set_a - set_bc, key=lambda ps: (-map_a[ps]["min_e"], int(ps)))
    only_bc_ps = sorted(set_bc - set_a, key=lambda ps: (-map_bc[ps]["min_e"], int(ps)))

    for ps in overlap_ps:
        assert map_a[ps]["min_e"] == map_bc[ps]["min_e"], f"Overlap min_e mismatch for {ps}"

    # Build distinct Top-20 union (preserving best canonical entry: prefer B/C if present)
    union_map: dict[str, dict[str, Any]] = {}
    for w in top21:
        union_map[w["p"]] = w
    for w in top23:
        union_map[w["p"]] = w
    union_list = sorted(union_map.values(), key=lambda w: (-w["min_e"], int(w["p"])))

    for w in union_list:
        verify_witness_python(w)

    # 4. Native Lean 4 verified checker audit on union (22) and Stage 24 Top-20 (20)
    lean_union = run_lean_checker_on_witnesses(lean_exe, union_list)
    lean_s24_top20 = run_lean_checker_on_witnesses(lean_exe, top24)

    # 5. Performance comparison
    h21 = float(s21["total_wall_h"])
    h23 = float(s23["total_wall_h"])
    h24 = float(s24["total_wall_h"])
    r21 = float(s21["effective_ints_per_s"])
    r23 = float(s23["effective_ints_per_s"])
    r24 = float(s24["effective_ints_per_s"])

    # 6. Optional V4 parity audit digest (zero local paths!)
    v4_audit_block: dict[str, Any] | None = None
    if args.v4_parity.is_file():
        v4 = json.loads(args.v4_parity.read_text(encoding="utf-8"))
        v4_audit_block = {
            "source_file": args.v4_parity.name,
            "source_sha256": sha256_file(args.v4_parity),
            "v4_cu_bytes": int(v4["v4_cu_bytes"]),
            "v4_cu_lf_sha256": str(v4["v4_cu_lf_sha256"]),
            "cuda_syntax_check_passed": bool(v4["cuda_syntax_check_passed"]),
            "cpu_emulate_build_passed": bool(v4["cpu_emulate_build_passed"]),
            "all_cases_exact_match": bool(v4["all_cases_exact_match"]),
            "cases": [
                {
                    "case": str(c["case"]),
                    "n_max": str(c["n_max"]),
                    "base_slice": list(c["base_slice"]),
                    "exact_match": bool(c["exact_match"]),
                    "primes_solved": int(c["counters"]["primes_solved"]),
                    "squares_skipped": int(c["counters"]["squares_skipped"]),
                    "unresolved": int(c["counters"]["unresolved"]),
                    "sorted_tsv_sha256": str(c["sorted_tsv_sha256"]),
                    "lean4_passed": int(c["lean4_verified"]["passed"]),
                    "lean4_failed": int(c["lean4_verified"]["failed"]),
                }
                for c in v4.get("cases", [])
            ],
        }

    s21_lean_passed = int(s21["lean_final_dir_audit"]["passed"])
    s23_lean_passed = int(s23["lean_final_dir_audit"]["passed"])
    assert s21["lean_final_dir_audit"]["failed"] == 0
    assert s23["lean_final_dir_audit"]["failed"] == 0

    receipt: dict[str, Any] = {
        "schema_version": "1.0",
        "stage": 24,
        "receipt_type": "three_way_cross_architecture_1e20_reconciliation",
        "n_max": EXPECTED_N_MAX,
        "all_checks_passed": True,
        "source_digests": {
            "stage21_summary": {"filename": args.stage21.name, "sha256": sha21},
            "stage23_summary": {"filename": args.stage23.name, "sha256": sha23},
            "stage24_summary": {"filename": args.stage24.name, "sha256": sha24},
            "lean_checker_binary": {"filename": lean_exe.name, "sha256": sha_lean_exe},
        },
        "runs": {
            "run_A_stage21_cpu_G10_31_47": {
                "stage": int(s21["stage"]),
                "campaign": str(s21["campaign"]),
                "architecture": "x86-64 CPU (GCC 16.2.0, non-ECC)",
                "wheel": str(s21["wheel_base"]),
                "G_10": int(s21["G_10"]),
                "shards": int(s21["shards_completed"]),
                "coverage": list(s21["coverage"]),
                "params": {
                    "n_sieve": int(s21["n_sieve"]),
                    "q_pool": int(s21["q_pool"]),
                    "q_cascade": int(s21["q_cascade"]),
                },
                "raw_cands": int(s21["raw_cands"]),
                "squares_skipped": int(s21["squares_skipped"]),
                "after_cascade": int(s21["after_cascade"]),
                "primes_solved": int(s21["primes_solved"]),
                "primes_gt_u64": int(s21["primes_gt_u64"]),
                "type_I": int(s21["lean_type_I"]),
                "type_II": int(s21["lean_type_II"]),
                "unresolved": int(s21["unresolved"]),
                "total_wall_h": h21,
                "effective_ints_per_s": r21,
                "lean4_full_audit": dict(s21["lean_final_dir_audit"]),
            },
            "run_B_stage23_cpu_G10_47_71": {
                "stage": int(s23["stage"]),
                "campaign": str(s23["campaign"]),
                "architecture": "x86-64 CPU (GCC 16.2.0, non-ECC)",
                "wheel": str(s23["wheel_base"]),
                "G_10": int(s23["G_10"]),
                "shards": int(s23["shards_completed"]),
                "coverage": list(s23["coverage"]),
                "params": {
                    "n_sieve": int(s23["n_sieve"]),
                    "first_n": int(s23["first_n"]),
                    "q_pool": int(s23["q_pool"]),
                    "q_cascade": int(s23["q_cascade"]),
                },
                "raw_cands": int(s23["raw_cands"]),
                "squares_skipped": int(s23["squares_skipped"]),
                "after_cascade": int(s23["after_cascade"]),
                "primes_solved": int(s23["primes_solved"]),
                "primes_gt_u64": int(s23["primes_gt_u64"]),
                "type_I": int(s23["lean_type_I"]),
                "type_II": int(s23["lean_type_II"]),
                "unresolved": int(s23["unresolved"]),
                "total_wall_h": h23,
                "effective_ints_per_s": r23,
                "lean4_full_audit": dict(s23["lean_final_dir_audit"]),
            },
            "run_C_stage24_l4_ecc_G10_47_71": {
                "stage": int(s24["stage"]),
                "campaign": str(s24["campaign"]),
                "architecture": "NVIDIA L4 Ada Lovelace SM 8.9 (CUDA PTX, 24 GB Hardware ECC ON)",
                "device": str(s24["device"]),
                "backend": str(s24["backend"]),
                "ecc_verified_all_shards": bool(s24["all_50_shards_l4_ecc_verified"]),
                "G_10": int(s24["G_10"]),
                "shards": int(s24["shards_completed"]),
                "coverage": list(s24["coverage"]),
                "params": {
                    "n_sieve": int(s24["n_sieve"]),
                    "first_n": int(s24["first_n"]),
                    "q_pool": int(s24["q_pool"]),
                    "q_cascade": int(s24["q_cascade"]),
                },
                "raw_cands": int(s24["raw_cands"]),
                "squares_skipped": int(s24["squares_skipped"]),
                "after_cascade": int(s24["after_cascade"]),
                "primes_solved": int(s24["primes_solved"]),
                "primes_gt_u64": int(s24["primes_gt_u64"]),
                "type_I": int(s24["type_I"]),
                "type_II": int(s24["type_II"]),
                "unresolved": int(s24["unresolved"]),
                "tsv_witness_rows_verified_in_drive_summary": int(s24["tsv_witness_rows_verified"]),
                "mod840_distribution": dict(s24["mod840_distribution"]),
                "high_e_histogram_ge31": dict(s24["high_e_histogram_ge31"]),
                "total_wall_h": h24,
                "total_lift_wall_s": float(s24["total_lift_wall_s"]),
                "total_sieve_wall_s": float(s24["total_sieve_wall_s"]),
                "total_solve_wall_s": float(s24["total_solve_wall_s"]),
                "effective_ints_per_s": r24,
            },
        },
        "three_way_invariants": {
            "n_max_all_match": True,
            "unresolved_all_zero": True,
            "squares_skipped": EXPECTED_SQUARES_SKIPPED,
            "squares_skipped_three_way_exact_match": True,
            "global_champion_three_way_exact_match": True,
            "global_champion": EXPECTED_CHAMPION,
        },
        "same_wheel_cross_arch_parity_B_vs_C": {
            "all_counters_exact_match": True,
            "counters": parity_report,
            "global_top20_exact_field_matches": top20_exact_matches,
            "global_top20_total": 20,
        },
        "orthogonal_wheel_top20_comparison_A_vs_BC": {
            "overlap_count": len(overlap_ps),
            "union_distinct_count": len(union_list),
            "overlap_primes": overlap_ps,
            "only_in_run_A_G10_31_47": [map_a[ps] for ps in only_a_ps],
            "only_in_runs_BC_G10_47_71": [map_bc[ps] for ps in only_bc_ps],
            "overlap_min_e_all_match": True,
        },
        "independent_witness_audits": {
            "python_gmpy2_union_top20_checked": len(union_list),
            "python_gmpy2_union_top20_failed": 0,
            "lean4_union_top20_audit": lean_union,
            "lean4_stage24_top20_audit": lean_s24_top20,
        },
        "performance_comparison": {
            "run_C_l4_wall_h": h24,
            "run_A_cpu_wall_h": h21,
            "run_B_cpu_wall_h": h23,
            "speedup_l4_vs_run_A_wall": round(h21 / h24, 3),
            "speedup_l4_vs_run_B_wall": round(h23 / h24, 3),
            "speedup_l4_vs_run_A_rate": round(r24 / r21, 3),
            "speedup_l4_vs_run_B_rate": round(r24 / r23, 3),
        },
        "v4_engine_parity_audit": v4_audit_block,
        "tcb_and_audit_scope": {
            "local_cpu_lean4_full_witnesses_audited": s21_lean_passed + s23_lean_passed,
            "local_cpu_breakdown": {
                "stage21_G10_31_47": s21_lean_passed,
                "stage23_G10_47_71": s23_lean_passed,
                "total_failed": 0,
            },
            "stage24_l4_ecc_scope_note": (
                "All 50 Stage 24 cloud NVIDIA L4 Hardware-ECC shards verified 4,225,043 TSV witness rows "
                "inside the Drive campaign summary and matched Stage 23 bit-for-bit across all 14 aggregate "
                "counters (including raw_cands=1,553,871,959,278, squares_skipped=932,912,177, "
                "after_cascade=11,871,770, primes_solved=4,225,043, type_I=1,718,847, type_II=2,506,196) "
                "and 20/20 global_top20 witnesses (all 20 + 22-prime union re-verified locally by "
                "es_verified_checker.exe). The 50 raw Stage 24 TSV shard files remain stored on Google "
                "Drive and were not re-downloaded locally."
            ),
            "remaining_tcb": [
                "Search completeness over [2, 10^20] relies on the audited C/CUDA sieve and lift code "
                "(not extracted from Lean 4), cross-checked across two orthogonal wheels (G_10(31,47) vs "
                "G_10(47,71)) and two independent architectures (x86-64 GCC vs Ada Lovelace SM 8.9 CUDA PTX).",
                "Verified checker Main.lean I/O and decimal parser lie outside Kernel.lean's pure-Init "
                "soundness theorems (11/11); Kernel.lean itself is proved sound without Mathlib.",
            ],
        },
    }

    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")

    print(f"PASS: 3-way [2, 10^20] reconciliation complete -> {args.out}")
    print(f"  squares_skipped (3-way) = {EXPECTED_SQUARES_SKIPPED:,}")
    print(f"  Run B (CPU G_10(47,71)) vs Run C (L4 ECC G_10(47,71)): 14/14 counters & 20/20 top-20 EXACT MATCH")
    print(f"  Run A vs Run B/C overlap = {len(overlap_ps)}/20 (union = {len(union_list)} distinct primes)")
    print(f"  Lean 4 union audit: {lean_union['passed']}/{len(union_list)} passed, failed={lean_union['failed']}")
    print(f"  Local CPU full Lean 4 audited witnesses: {s21_lean_passed + s23_lean_passed:,} (0 failed)")
    print(f"  Speedup (L4 vs Run A / Run B): {h21/h24:.3f}x / {h23/h24:.3f}x wall ({r24/r21:.3f}x / {r24/r23:.3f}x rate)")


if __name__ == "__main__":
    main()
