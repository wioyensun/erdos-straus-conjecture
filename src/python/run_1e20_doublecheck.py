"""Resumable 200-Shard Orchestrator for Heterogeneous Second-Wheel [2, 10^20] Double-Check.

Uses:
  - `stage23_g10_doublecheck_engine` (streaming G_10(47, 71) slice lifter + Barrett Stage B
    cascade + hybrid 64/128-bit engine, orthogonal to Stage 21's G_10(31, 47) wheel).
  - `es_verified_checker` (pure-Lean 4 native witness checker with `--max-n <N>`) for live
    per-shard verification and final whole-directory audit.

At completion, cross-checks exact `squares_skipped`, `unresolved == 0`, and global Top-20
champion parity against `data/stage21_1e20_full_summary.json`.

Usage:
  python -u src/python/run_1e20_doublecheck.py --resume
"""

from __future__ import annotations

import argparse
import json
import os
import struct
import subprocess
import time
from decimal import Decimal
from pathlib import Path
from typing import Any

from es_paths import data_dir, resolve_exe, resolve_shards_dir, resolve_wheel

EXPECTED_G10 = 86357465234040


def read_wheel_header(path: Path) -> tuple[int, int, int]:
    with path.open("rb") as fh:
        magic, G, m_last, nR = struct.unpack("<QQII", fh.read(24))
    assert magic == 0x4553573847380001, f"Bad wheel magic: {hex(magic)}"
    return G, m_last, nR


def atomic_write_json(path: Path, data: dict[str, Any]) -> None:
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def parse_target_int(raw: str) -> int:
    if raw.isdigit():
        return int(raw)
    val = Decimal(raw)
    assert val == val.to_integral_value(), f"Non-integer target: {raw}"
    return int(val)


def main() -> None:
    ap = argparse.ArgumentParser(description="Heterogeneous G_10(47, 71) [2, 10^20] double-check with live Lean 4 auditing")
    ap.add_argument("--target", type=str, default="100000000000000000000")
    ap.add_argument("--wheel", type=str, default="wheel_G9_47.bin")
    ap.add_argument("--m10", type=int, default=71)
    ap.add_argument("--shards", type=int, default=200)
    ap.add_argument("--max-kill-d", type=int, default=1000000)
    ap.add_argument("--n-sieve", type=int, default=64)
    ap.add_argument("--first-n", type=int, default=8)
    ap.add_argument("--q-pool", type=int, default=800)
    ap.add_argument("--q-cascade", type=int, default=8000)
    ap.add_argument("--exe", type=str, default=None)
    ap.add_argument("--lean-checker", type=str, default=None)
    ap.add_argument("--state-dir", type=str, default="campaign_shards")
    ap.add_argument("--threads", type=int, default=16)
    ap.add_argument("--resume", action="store_true")
    args = ap.parse_args()
    assert 1 <= args.threads <= 64, f"Invalid --threads={args.threads} (must be in [1, 64])"

    script_dir = Path(__file__).resolve().parent
    exe = resolve_exe("stage23_g10_doublecheck_engine", override=args.exe, script_dir=script_dir)
    lean_exe = resolve_exe("es_verified_checker", override=args.lean_checker, script_dir=script_dir)
    wheel = resolve_wheel(args.wheel, script_dir=script_dir)

    n_max = parse_target_int(args.target)
    assert 0 < n_max < (1 << 127), f"Target out of range: {n_max}"
    n_max_str = str(n_max)
    G9, m9, nR9 = read_wheel_header(wheel)
    m10 = args.m10
    G10 = G9 * m10
    assert G10 == EXPECTED_G10 or m9 != 47 or m10 != 71, (
        f"Unexpected G_10={G10} (expected {EXPECTED_G10})"
    )

    sdir = resolve_shards_dir(f"1e20_g10_m{m9}_{m10}", args.state_dir)
    sdir.mkdir(parents=True, exist_ok=True)
    state_file = sdir / "campaign_state.json"

    state: dict[str, Any] = {
        "n_max": n_max_str,
        "wheel_base": wheel.name,
        "G_9": G9,
        "G_10": G10,
        "m9": m9,
        "m10": m10,
        "nR9": nR9,
        "shards": args.shards,
        "max_kill_d": args.max_kill_d,
        "n_sieve": args.n_sieve,
        "first_n": args.first_n,
        "q_pool": args.q_pool,
        "q_cascade": args.q_cascade,
        "done": {},
    }
    if args.resume and state_file.exists():
        loaded = json.loads(state_file.read_text(encoding="utf-8"))
        assert (
            loaded["n_max"] == n_max_str
            and loaded["nR9"] == nR9
            and loaded["shards"] == args.shards
            and loaded["m10"] == m10
        ), "State file parameters do not match CLI arguments!"
        state = loaded

    per = (nR9 + args.shards - 1) // args.shards
    t_campaign = time.perf_counter()

    print(
        f"=== STAGE 23 HETEROGENEOUS 10^20 DOUBLE-CHECK: {args.shards} shards x ~{per} base residues "
        f"(nR9={nR9}, G_10({m9},{m10})={G10}) ===\n"
        f"  Engine : {exe}\n"
        f"  Lean   : {lean_exe}\n"
        f"  Wheel  : {wheel}\n"
        f"  Params : threads={args.threads}, n_sieve={args.n_sieve}, first_n={args.first_n}, q_pool={args.q_pool}, q_casc={args.q_cascade}, max_kill_d={args.max_kill_d}\n"
        f"  State  : {sdir}\n",
        flush=True,
    )

    for sid in range(args.shards):
        key = str(sid)
        if key in state["done"]:
            prev = state["done"][key]
            if prev.get("lean_verified") == prev.get("primes_solved"):
                continue

        b0 = sid * per
        b1 = min(nR9, (sid + 1) * per)
        if b0 >= b1:
            continue

        out_json = sdir / f"shard_{sid:04d}.json"
        out_tsv = sdir / f"witnesses_{sid:04d}.tsv"
        cmd = [
            str(exe), "--run",
            n_max_str, str(wheel), str(m10),
            str(args.max_kill_d), str(args.n_sieve), str(args.first_n),
            str(args.q_pool), str(args.q_cascade),
            str(b0), str(b1), str(out_json), str(out_tsv),
            str(args.threads),
        ]
        print(f"[shard {sid+1:3d}/{args.shards}] base [{b0}, {b1}) running...", flush=True)
        proc = subprocess.run(cmd, cwd=str(sdir.parent.parent.parent), check=False)
        if proc.returncode != 0:
            raise SystemExit(f"FATAL: shard {sid} exited with code {proc.returncode}")

        res = json.loads(out_json.read_text(encoding="utf-8"))
        assert res["unresolved"] == 0, f"UNRESOLVED prime in shard {sid}!"
        assert res["base_slice"] == [b0, b1], f"Slice mismatch in shard {sid}: {res['base_slice']} vs [{b0}, {b1}]"
        assert res["n_max"] == n_max_str, f"n_max mismatch in shard {sid}: {res['n_max']}"
        assert res["G_10"] == G10, f"G_10 mismatch in shard {sid}: {res['G_10']}"

        primes_solved = int(res["primes_solved"])
        lean_verified = 0
        lean_t1 = 0
        lean_t2 = 0
        lean_ms = 0
        if primes_solved > 0:
            lproc = subprocess.run(
                [str(lean_exe), "--witness-file", str(out_tsv), "--max-n", n_max_str],
                text=True,
                encoding="utf-8",
                errors="replace",
                capture_output=True,
                check=False,
            )
            if lproc.returncode != 0:
                raise SystemExit(
                    f"FATAL: Lean 4 witness audit FAILED on shard {sid} (rc={lproc.returncode}):\n"
                    f"{lproc.stdout}\n{lproc.stderr}"
                )
            lean_line = [ln.strip() for ln in lproc.stdout.splitlines() if ln.strip()][-1]
            lean_res = json.loads(lean_line)
            assert lean_res["failed"] == 0, f"Lean 4 reported failures on shard {sid}: {lean_res}"
            assert lean_res["passed"] == primes_solved, (
                f"Lean 4 count mismatch on shard {sid}: passed={lean_res['passed']} != primes={primes_solved}"
            )
            lean_verified = int(lean_res["passed"])
            lean_t1 = int(lean_res["type_I"])
            lean_t2 = int(lean_res["type_II"])
            lean_ms = int(lean_res["elapsed_ms"])

        state["done"][key] = {
            "b0": b0,
            "b1": b1,
            "threads": res.get("threads", args.threads),
            "lift_wall_s": res["lift_wall_s"],
            "sieve_wall_s": res["sieve_wall_s"],
            "total_wall_s": res["total_wall_s"],
            "raw_cands": res["raw_cands"],
            "squares_skipped": res["squares_skipped"],
            "after_cascade": res["after_cascade"],
            "primes_solved": primes_solved,
            "primes_gt_u64": res["primes_gt_u64"],
            "lean_verified": lean_verified,
            "lean_type_I": lean_t1,
            "lean_type_II": lean_t2,
            "lean_ms": lean_ms,
            "max_p": res["max_p"],
            "top_survivors": res["top_survivors"][:5],
        }
        atomic_write_json(state_file, state)

        done_n = len(state["done"])
        avg_s = sum(v["total_wall_s"] for v in state["done"].values()) / done_n
        eta_h = (avg_s * (args.shards - done_n)) / 3600.0
        cum_p = sum(v["primes_solved"] for v in state["done"].values())
        cum_l = sum(v["lean_verified"] for v in state["done"].values())
        rate = float(res["total_ints_per_s"])
        print(
            f"  done {done_n:3d}/{args.shards} | shard={res['total_wall_s']:.2f}s (lift={res['lift_wall_s']:.2f}s) | "
            f"rate={rate:.3e} | p={primes_solved} (lean={lean_verified} in {lean_ms}ms) | "
            f"cum={cum_p}/{cum_l} | ETA={eta_h:.2f} h",
            flush=True,
        )

    # Verify exact gap-free [0, nR9) coverage
    entries = sorted(state["done"].values(), key=lambda v: v["b0"])
    expected_b = 0
    for ent in entries:
        assert ent["b0"] == expected_b, f"Coverage gap/overlap at {ent['b0']} (expected {expected_b})"
        expected_b = ent["b1"]
    assert expected_b == nR9, f"Final coverage {expected_b} != {nR9}"

    tot_raw = sum(v["raw_cands"] for v in entries)
    tot_sq = sum(v["squares_skipped"] for v in entries)
    tot_casc = sum(v["after_cascade"] for v in entries)
    tot_p = sum(v["primes_solved"] for v in entries)
    tot_gt64 = sum(v["primes_gt_u64"] for v in entries)
    tot_lean = sum(v["lean_verified"] for v in entries)
    tot_t1 = sum(v["lean_type_I"] for v in entries)
    tot_t2 = sum(v["lean_type_II"] for v in entries)
    tot_lift_s = sum(v["lift_wall_s"] for v in entries)
    tot_sieve_s = sum(v["sieve_wall_s"] for v in entries)
    tot_wall_s = sum(v["total_wall_s"] for v in entries)

    # Final whole-directory Lean 4 audit across all 200 TSV files
    print(f"\n=== RUNNING FINAL WHOLE-DIRECTORY LEAN 4 AUDIT ON {sdir} ===", flush=True)
    fproc = subprocess.run(
        [str(lean_exe), "--witnesses-dir", str(sdir), "--max-n", n_max_str],
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
        check=False,
    )
    if fproc.returncode != 0:
        raise SystemExit(f"FATAL: final directory Lean 4 audit failed (rc={fproc.returncode}):\n{fproc.stdout}\n{fproc.stderr}")
    final_lean = json.loads([ln.strip() for ln in fproc.stdout.splitlines() if ln.strip()][-1])
    assert final_lean["failed"] == 0 and final_lean["passed"] == tot_p, f"Final Lean mismatch: {final_lean} vs {tot_p}"

    # Merge global Top 20 survivors
    by_p: dict[str, dict[str, Any]] = {}
    for ent in entries:
        for row in ent.get("top_survivors", []):
            ps = str(row["p"])
            if ps not in by_p or int(row["min_e"]) > int(by_p[ps]["min_e"]):
                by_p[ps] = row
    global_top20 = sorted(by_p.values(), key=lambda r: (-int(r["min_e"]), int(r["p"])))[:20]

    # Cross-check against Stage 21 (G_10(31, 47)) full summary
    s21_path = data_dir(script_dir) / "stage21_1e20_full_summary.json"
    cross_check: dict[str, Any] = {}
    if s21_path.exists():
        s21 = json.loads(s21_path.read_text(encoding="utf-8"))
        s21_sq = int(s21["squares_skipped"])
        s21_top = s21.get("global_top20", [])
        s21_champ = str(s21_top[0]["p"]) if s21_top else None
        s21_champ_e = int(s21_top[0]["min_e"]) if s21_top else None
        s23_champ = str(global_top20[0]["p"]) if global_top20 else None
        s23_champ_e = int(global_top20[0]["min_e"]) if global_top20 else None
        s21_set = {str(r["p"]) for r in s21_top}
        s23_set = {str(r["p"]) for r in global_top20}
        cross_check = {
            "stage21_G_10": int(s21["G_10"]),
            "stage21_squares_skipped": s21_sq,
            "stage23_squares_skipped": tot_sq,
            "squares_exact_match": (tot_sq == s21_sq),
            "stage21_champion_p": s21_champ,
            "stage21_champion_min_e": s21_champ_e,
            "stage23_champion_p": s23_champ,
            "stage23_champion_min_e": s23_champ_e,
            "champion_exact_match": (s21_champ == s23_champ and s21_champ_e == s23_champ_e),
            "top20_overlap_count": len(s21_set & s23_set),
        }

    summary = {
        "stage": 23,
        "campaign": f"doublecheck_1e20_G10_{m9}_{m10}",
        "n_max": n_max_str,
        "wheel_base": wheel.name,
        "G_9": G9,
        "G_10": G10,
        "m9": m9,
        "m10": m10,
        "nR9": nR9,
        "shards_completed": len(entries),
        "coverage": [0, expected_b],
        "max_kill_d": args.max_kill_d,
        "n_sieve": args.n_sieve,
        "first_n": args.first_n,
        "q_pool": args.q_pool,
        "q_cascade": args.q_cascade,
        "raw_cands": tot_raw,
        "squares_skipped": tot_sq,
        "after_cascade": tot_casc,
        "primes_solved": tot_p,
        "primes_gt_u64": tot_gt64,
        "unresolved": 0,
        "lean_verified_per_shard": tot_lean,
        "lean_type_I": tot_t1,
        "lean_type_II": tot_t2,
        "lean_final_dir_audit": final_lean,
        "total_lift_wall_s": round(tot_lift_s, 3),
        "total_sieve_wall_s": round(tot_sieve_s, 3),
        "total_wall_s": round(tot_wall_s, 3),
        "total_wall_h": round(tot_wall_s / 3600.0, 4),
        "effective_ints_per_s": float(n_max) / tot_wall_s,
        "orchestrator_elapsed_s": round(time.perf_counter() - t_campaign, 2),
        "cross_check_vs_stage21": cross_check,
        "global_top20": global_top20,
    }
    out_summary = data_dir(script_dir) / "stage23_1e20_doublecheck_summary.json"
    atomic_write_json(out_summary, summary)
    print(
        f"\n=== HETEROGENEOUS 10^20 DOUBLE-CHECK COMPLETE ===\n"
        f"  Shards={len(entries)}/{args.shards} | coverage=[0, {expected_b}) | unresolved=0\n"
        f"  Primes={tot_p:,} (gt 2^64={tot_gt64:,}) | Lean4={final_lean['passed']:,}/{tot_p:,} PASS\n"
        f"  Cross-check vs Stage 21: {cross_check}\n"
        f"  Total wall={tot_wall_s/3600:.3f} h | avg rate={float(n_max)/tot_wall_s:.3e} ints/s\n"
        f"  Summary -> {out_summary}",
        flush=True,
    )


if __name__ == "__main__":
    main()
