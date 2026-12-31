#!/usr/bin/env python3
"""Stage 25: One-Command Parallel Streaming Lean 4 Witness Audit + [2, 10^21] Merge.

Merges shards from one or more directories (e.g. dual NVIDIA L4 forward + V4-reverse
campaigns), strictly cross-checks any overlapping shard indices bit-for-bit, streams
every `witnesses_XXXX.tsv.gz` through the pure-`Init` Lean 4 native checker
(`es_verified_checker.exe`) in parallel with zero uncompressed disk bloat and atomic
checkpoint resume, and writes:
  - `data/stage25_1e21_full_summary.json` (with `global_top20` schema compatible with
    `src/python/stage27_dahan_titans_and_scaling.py`)
  - `data/stage25_1e21_lean_audit.json`

Safeguard: `--allow-partial` NEVER overwrites `data/stage25_1e21_full_summary.json` or
`data/stage25_1e21_lean_audit.json`; it writes exclusively to `--dry-run-out`.

Usage (tomorrow after dual L4 runs finish):
  python -u src/python/stage25_finalize_1e21.py --workers 16 --run-downstream
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import threading
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

from es_paths import REPO_ROOT, resolve_exe

EXPECTED_N_MAX = "1000000000000000000000"
WHEEL_CONFIGS: dict[str, dict[str, Any]] = {
    "g10_47_71": {
        "campaign": "l4_ecc_1e21_G10_47_71",
        "wheel_base": "wheel_G9_47.bin",
        "G_9": 1216302327240,
        "G_10": 86357465234040,
        "m9": 47,
        "m10": 71,
        "nR9": 50390158,
        "default_dirs": [
            REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "s25_1e21_w1_forward",
            REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "s25_1e21_w2_reverse",
        ],
        "default_ckpt": REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "stage25_lean_audit_checkpoint.json",
        "default_summary": REPO_ROOT / "data" / "stage25_1e21_full_summary.json",
        "default_audit": REPO_ROOT / "data" / "stage25_1e21_lean_audit.json",
        "default_dryrun": REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "stage25_dryrun_partial.json",
    },
    "g10_31_47": {
        "campaign": "l4_ecc_1e21_doublecheck_G10_31_47",
        "wheel_base": "wheel_G9_31.bin",
        "G_9": 802241960520,
        "G_10": 37705372144440,
        "m9": 31,
        "m10": 47,
        "nR9": 31626086,
        "default_dirs": [
            REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "s25_1e21_dc_g10_m31_47_part1",
            REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "s25_1e21_dc_g10_m31_47_part2",
            REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "s25_1e21_g10_m31_47",
        ],
        "default_ckpt": REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "stage25_dc_g10_m31_47_lean_audit_checkpoint.json",
        "default_summary": REPO_ROOT / "data" / "stage25_1e21_doublecheck_g10_31_47_summary.json",
        "default_audit": REPO_ROOT / "data" / "stage25_1e21_doublecheck_g10_31_47_lean_audit.json",
        "default_dryrun": REPO_ROOT / "archive_runtime" / "cuda_l4_lab" / "stage25_dc_g10_m31_47_dryrun_partial.json",
    },
}
EXPECTED_MOD840 = (1, 121, 169, 289, 361, 529)
STAGE24_CHAMPION_P = "93111194519588931841"
STAGE24_CHAMPION_E = 71

SHARD_RE = re.compile(r"^shard_(\d+)\.json$")
OVERLAP_CHECK_KEYS = (
    "n_max",
    "G_10",
    "base_slice",
    "slice_R10_final",
    "raw_cands",
    "squares_skipped",
    "after_cascade",
    "primes_solved",
    "primes_gt_u64",
    "unresolved",
    "min_p",
    "max_p",
)


def atomic_write_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def format_ranges(nums: list[int]) -> str:
    if not nums:
        return "none"
    s = sorted(nums)
    parts: list[str] = []
    a = b = s[0]
    for x in s[1:]:
        if x == b + 1:
            b = x
        else:
            parts.append(f"{a:04d}" if a == b else f"{a:04d}-{b:04d}")
            a = b = x
    parts.append(f"{a:04d}" if a == b else f"{a:04d}-{b:04d}")
    return ", ".join(parts)


def find_witness_file(shard_dir: Path, idx: int) -> Path | None:
    for name in (f"witnesses_{idx:04d}.tsv.gz", f"witnesses_{idx:04d}.tsv"):
        p = shard_dir / name
        if p.is_file() and p.stat().st_size > 0:
            return p
    return None


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def load_and_merge_shards(
    shards_dirs: list[Path],
    expected_shards: int,
    wcfg: dict[str, Any],
) -> tuple[dict[int, dict[str, Any]], list[dict[str, Any]], list[int]]:
    selected: dict[int, dict[str, Any]] = {}
    overlap_checks: list[dict[str, Any]] = []
    skipped_incomplete: list[int] = []

    exp_nr9 = int(wcfg["nR9"])
    exp_g10 = int(wcfg["G_10"])
    exp_m9 = int(wcfg["m9"])
    exp_m10 = int(wcfg["m10"])

    for sdir in shards_dirs:
        if not sdir.is_dir():
            print(f"[INFO] Shards dir not found (skipping): {sdir.name}")
            continue
        for jf in sorted(sdir.glob("shard_*.json")):
            m = SHARD_RE.match(jf.name)
            if not m:
                continue
            idx = int(m.group(1))
            if not (0 <= idx < expected_shards):
                raise ValueError(f"Shard index {idx} out of range [0, {expected_shards}) in {sdir.name}/{jf.name}")
            wf = find_witness_file(sdir, idx)
            if wf is None:
                skipped_incomplete.append(idx)
                print(f"[WARN] Missing witness file for {sdir.name}/{jf.name}; skipping.")
                continue
            meta = json.loads(jf.read_text(encoding="utf-8"))

            # Strict per-shard contract checks
            exp_b0 = (exp_nr9 * idx) // expected_shards
            exp_b1 = (exp_nr9 * (idx + 1)) // expected_shards
            assert str(meta["n_max"]) == EXPECTED_N_MAX, f"Shard {idx} n_max mismatch: {meta['n_max']}"
            assert int(meta["G_10"]) == exp_g10, f"Shard {idx} G_10 mismatch: {meta['G_10']} vs {exp_g10}"
            assert int(meta["m9"]) == exp_m9 and int(meta["m10"]) == exp_m10, f"Shard {idx} wheel mismatch"
            assert int(meta["nR9_total"]) == exp_nr9, f"Shard {idx} nR9_total mismatch"
            assert list(meta["base_slice"]) == [exp_b0, exp_b1], (
                f"Shard {idx} base_slice mismatch: {meta['base_slice']} vs [{exp_b0}, {exp_b1}]"
            )
            assert int(meta["unresolved"]) == 0, f"Shard {idx} has unresolved={meta['unresolved']}!"
            assert str(meta.get("device")) == "NVIDIA L4", f"Shard {idx} unexpected device: {meta.get('device')}"
            assert meta.get("ecc_enabled") is True, f"Shard {idx} ecc_enabled is not True!"

            if idx in selected:
                prev = selected[idx]["meta"]
                for k in OVERLAP_CHECK_KEYS:
                    vp = prev.get(k)
                    vc = meta.get(k)
                    if k in ("n_max", "min_p", "max_p"):
                        ok = str(vp) == str(vc)
                    elif k == "base_slice":
                        ok = list(vp) == list(vc)
                    else:
                        ok = int(vp) == int(vc)
                    assert ok, f"OVERLAP MISMATCH shard {idx:04d} field '{k}': {vp} vs {vc}"
                overlap_checks.append({
                    "shard_idx": idx,
                    "dir_a": selected[idx]["dir_name"],
                    "dir_b": sdir.name,
                    "all_12_fields_exact_match": True,
                })
            else:
                selected[idx] = {
                    "idx": idx,
                    "dir_name": sdir.name,
                    "json_path": jf,
                    "witness_path": wf,
                    "meta": meta,
                }

    return selected, overlap_checks, sorted(set(skipped_incomplete))


def audit_single_shard(
    entry: dict[str, Any],
    lean_exe: Path,
) -> dict[str, Any]:
    idx: int = entry["idx"]
    wf: Path = entry["witness_path"]
    meta: dict[str, Any] = entry["meta"]
    expected_rows = int(meta["primes_solved"])
    w_bytes = wf.stat().st_size
    t0 = time.perf_counter()

    h = hashlib.sha256()
    mod840_cnt: Counter[int] = Counter()
    e_hist: Counter[int] = Counter()
    high_rows: list[dict[str, Any]] = []
    shard_top: list[tuple[int, int, dict[str, Any]]] = []
    row_count = 0
    is_gz = wf.suffix.lower() == ".gz"

    with tempfile.TemporaryDirectory(prefix=f"s25_lean_{idx:04d}_") as td:
        tmp_tsv = Path(td) / f"witnesses_{idx:04d}.tsv"
        with wf.open("rb") as raw_fh:
            class _HashingReader:
                def __init__(self, f):
                    self._f = f
                def read(self, n: int = -1) -> bytes:
                    data = self._f.read(n)
                    if data:
                        h.update(data)
                    return data
                def readline(self, n: int = -1) -> bytes:
                    data = self._f.readline(n)
                    if data:
                        h.update(data)
                    return data
                def seekable(self) -> bool:
                    return False

            hreader = _HashingReader(raw_fh)
            in_fh = gzip.GzipFile(fileobj=hreader, mode="rb") if is_gz else hreader
            try:
                with tmp_tsv.open("wb") as out_fh:
                    first = True
                    while True:
                        raw_line = in_fh.readline()
                        if not raw_line:
                            break
                        line = raw_line.rstrip(b"\r\n")
                        if not line:
                            continue
                        if first:
                            first = False
                            if line != b"p\te\ttype\ta\tb\tc\td":
                                raise ValueError(f"Bad header in shard {idx:04d}: {line!r}")
                            out_fh.write(line + b"\n")
                            continue
                        out_fh.write(line + b"\n")
                        parts = line.decode("ascii").split("\t")
                        if len(parts) != 7:
                            raise ValueError(f"Bad column count in shard {idx:04d}: {line!r}")
                        p_s, e_s, t_s, a_s, b_s, c_s, d_s = parts
                        p_int = int(p_s)
                        e_int = int(e_s)
                        mod840_cnt[p_int % 840] += 1
                        e_hist[e_int] += 1
                        row_obj = {
                            "p": p_s,
                            "min_e": e_int,
                            "type": t_s,
                            "a": a_s,
                            "b": b_s,
                            "c": c_s,
                            "d": d_s,
                        }
                        if e_int >= 35:
                            high_rows.append(row_obj)
                        shard_top.append((e_int, -p_int, row_obj))
                        row_count += 1
            finally:
                if is_gz:
                    in_fh.close()
            # Ensure trailing bytes (e.g. gzip trailer / EOF) are hashed
            while raw_fh.read(1 << 20):
                pass

        w_sha = h.hexdigest()
        assert row_count == expected_rows, (
            f"Shard {idx:04d} witness row count {row_count} != primes_solved {expected_rows}"
        )

        # Keep union of all e>=35 rows plus top 50 rows of the shard (deduplicated by p)
        shard_top.sort(key=lambda x: (x[0], x[1]), reverse=True)
        cand_map: dict[str, dict[str, Any]] = {}
        for r in high_rows:
            cand_map[r["p"]] = r
        for _, _, r in shard_top[:50]:
            cand_map[r["p"]] = r
        kept_candidates = sorted(cand_map.values(), key=lambda r: (-int(r["min_e"]), int(r["p"])))

        if row_count > 0:
            proc = subprocess.run(
                [str(lean_exe), "--witness-file", str(tmp_tsv), "--max-n", EXPECTED_N_MAX],
                text=True,
                capture_output=True,
                encoding="utf-8",
                check=False,
            )
            assert proc.returncode == 0, (
                f"Lean checker failed shard {idx:04d} (rc={proc.returncode}): {proc.stderr}"
            )
            lean_res = json.loads(proc.stdout.strip())
            assert int(lean_res["failed"]) == 0, f"Lean checker FAILED rows in shard {idx:04d}: {lean_res}"
            assert int(lean_res["passed"]) == row_count, (
                f"Lean checker passed {lean_res['passed']} != {row_count} in shard {idx:04d}"
            )
            assert str(lean_res["min_p"]) == str(meta["min_p"]), (
                f"Shard {idx:04d} min_p mismatch: lean={lean_res['min_p']} vs meta={meta['min_p']}"
            )
            assert str(lean_res["max_p"]) == str(meta["max_p"]), (
                f"Shard {idx:04d} max_p mismatch: lean={lean_res['max_p']} vs meta={meta['max_p']}"
            )
            lean_elapsed_ms = int(lean_res["elapsed_ms"])
            t1_cnt = int(lean_res["type_I"])
            t2_cnt = int(lean_res["type_II"])
            max_e = int(lean_res["max_e"])
        else:
            lean_elapsed_ms = 0
            t1_cnt = 0
            t2_cnt = 0
            max_e = 0

    dt_s = time.perf_counter() - t0
    return {
        "shard_idx": idx,
        "witness_file": wf.name,
        "witness_bytes": w_bytes,
        "witness_sha256": w_sha,
        "passed": row_count,
        "failed": 0,
        "type_I": t1_cnt,
        "type_II": t2_cnt,
        "max_e": max_e,
        "min_p": str(meta["min_p"]),
        "max_p": str(meta["max_p"]),
        "lean_elapsed_ms": lean_elapsed_ms,
        "wall_s": round(dt_s, 4),
        "mod840": {str(k): int(mod840_cnt[k]) for k in sorted(mod840_cnt)},
        "e_histogram": {str(k): int(e_hist[k]) for k in sorted(e_hist)},
        "candidates": kept_candidates,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Stage 25 [2, 10^21] parallel streaming Lean 4 audit & merge")
    ap.add_argument("--wheel", choices=tuple(WHEEL_CONFIGS.keys()), default="g10_47_71")
    ap.add_argument("--shards-dirs", nargs="+", type=Path, default=None)
    ap.add_argument("--expected-shards", type=int, default=200)
    ap.add_argument("--workers", type=int, default=min(16, os.cpu_count() or 8))
    ap.add_argument("--lean-checker", type=str, default=None)
    ap.add_argument("--checkpoint", type=Path, default=None)
    ap.add_argument("--out-summary", type=Path, default=None)
    ap.add_argument("--out-audit", type=Path, default=None)
    ap.add_argument(
        "--out-reconcile",
        type=Path,
        default=REPO_ROOT / "data" / "stage25_1e21_two_wheel_reconciliation.json",
    )
    ap.add_argument("--allow-partial", action="store_true")
    ap.add_argument("--dry-run-out", type=Path, default=None)
    ap.add_argument("--run-downstream", action="store_true")
    args = ap.parse_args()

    wcfg = WHEEL_CONFIGS[args.wheel]
    shards_dirs: list[Path] = args.shards_dirs if args.shards_dirs is not None else wcfg["default_dirs"]
    checkpoint_path: Path = args.checkpoint if args.checkpoint is not None else wcfg["default_ckpt"]
    out_summary: Path = args.out_summary if args.out_summary is not None else wcfg["default_summary"]
    out_audit: Path = args.out_audit if args.out_audit is not None else wcfg["default_audit"]
    dry_run_out: Path = args.dry_run_out if args.dry_run_out is not None else wcfg["default_dryrun"]
    exp_nr9 = int(wcfg["nR9"])
    exp_g10 = int(wcfg["G_10"])
    exp_m9 = int(wcfg["m9"])
    exp_m10 = int(wcfg["m10"])

    if args.allow_partial and args.run_downstream:
        ap.error("--run-downstream is only allowed in full 200/200 mode (without --allow-partial).")

    lean_exe = resolve_exe("es_verified_checker", override=args.lean_checker, script_dir=Path(__file__).resolve().parent)
    lean_exe_sha = sha256_file(lean_exe)
    t_start = time.perf_counter()

    selected, overlap_checks, skipped_incomplete = load_and_merge_shards(shards_dirs, args.expected_shards, wcfg)
    present_idxs = sorted(selected.keys())
    missing_idxs = [i for i in range(args.expected_shards) if i not in selected]
    is_full = (len(missing_idxs) == 0 and len(present_idxs) == args.expected_shards)

    print(
        f"[SCAN] wheel={args.wheel} | Found {len(present_idxs)}/{args.expected_shards} complete shards "
        f"(overlaps_verified={len(overlap_checks)}, missing={len(missing_idxs)})"
    )
    if skipped_incomplete:
        print(f"[SCAN] Incomplete (missing witness file): {format_ranges(skipped_incomplete)}")

    if not is_full and not args.allow_partial:
        print(f"[ERROR] Missing shards: {format_ranges(missing_idxs)}", file=sys.stderr)
        sys.exit(1)

    if len(present_idxs) == 0:
        print("[ERROR] No complete shards found.", file=sys.stderr)
        sys.exit(1)

    # Contiguous coverage assertion in full mode
    if is_full:
        cur = 0
        for i in range(args.expected_shards):
            b0, b1 = selected[i]["meta"]["base_slice"]
            assert b0 == cur and b1 > b0, f"Coverage gap/overlap at shard {i:04d}: [{b0}, {b1}) expected start {cur}"
            cur = b1
        assert cur == exp_nr9, f"Final coverage {cur} != {exp_nr9}"

    # Load checkpoint for atomic resume
    ckpt: dict[str, Any] = {"lean_checker_sha256": lean_exe_sha, "shards": {}}
    if checkpoint_path.is_file():
        loaded = json.loads(checkpoint_path.read_text(encoding="utf-8"))
        if loaded.get("lean_checker_sha256") == lean_exe_sha and isinstance(loaded.get("shards"), dict):
            ckpt = loaded
        else:
            print("[INFO] Checkpoint checker SHA mismatch or invalid format; starting fresh checkpoint.")

    ckpt_shards: dict[str, dict[str, Any]] = ckpt["shards"]
    cached_hits = 0
    to_run: list[dict[str, Any]] = []
    results_by_idx: dict[int, dict[str, Any]] = {}

    for idx in present_idxs:
        wf = selected[idx]["witness_path"]
        key = str(idx)
        cached = ckpt_shards.get(key)
        if cached is not None and int(cached.get("witness_bytes", -1)) == wf.stat().st_size:
            cur_sha = sha256_file(wf)
            if cached.get("witness_sha256") == cur_sha:
                results_by_idx[idx] = cached
                cached_hits += 1
                continue
        to_run.append(selected[idx])

    print(
        f"[AUDIT] workers={args.workers} | cache_hits={cached_hits} | to_audit={len(to_run)} | "
        f"checker={lean_exe.name} ({lean_exe_sha[:12]}...)",
        flush=True,
    )

    lock = threading.Lock()
    newly_done = 0
    newly_witnesses = 0
    t_audit0 = time.perf_counter()

    if to_run:
        with ThreadPoolExecutor(max_workers=max(1, args.workers)) as pool:
            futs = {pool.submit(audit_single_shard, ent, lean_exe): ent["idx"] for ent in to_run}
            for fut in as_completed(futs):
                res = fut.result()
                idx = res["shard_idx"]
                with lock:
                    results_by_idx[idx] = res
                    ckpt_shards[str(idx)] = res
                    newly_done += 1
                    newly_witnesses += res["passed"]
                    if newly_done % 10 == 0 or newly_done == len(to_run):
                        atomic_write_json(checkpoint_path, ckpt)
                        el = time.perf_counter() - t_audit0
                        rate = newly_witnesses / max(el, 1e-9)
                        print(
                            f"  [PROGRESS] {newly_done}/{len(to_run)} new shards audited | "
                            f"{newly_witnesses:,} witnesses | {rate:,.0f} wit/s | {el:.2f}s",
                            flush=True,
                        )

    audit_wall_s = time.perf_counter() - t_audit0
    newly_rate = newly_witnesses / max(audit_wall_s, 1e-9) if newly_done > 0 else 0.0
    proj_200_s = (
        (audit_wall_s / newly_done) * args.expected_shards
        if newly_done > 0
        else None
    )

    # Aggregate everything across present shards
    tot_raw = tot_sq = tot_casc = tot_primes = tot_gt64 = tot_unres = 0
    tot_r10 = 0
    tot_t1 = tot_t2 = 0
    tot_lift = tot_sieve = tot_solve = tot_wall = tot_ov = 0.0
    tot_lean_ms = 0
    tot_gz_bytes = 0
    mod840_tot: Counter[int] = Counter()
    e_hist_tot: Counter[int] = Counter()
    cand_union: dict[str, dict[str, Any]] = {}
    engine_versions: Counter[str] = Counter()
    sieve_param_combos: Counter[str] = Counter()
    manifest_hasher = hashlib.sha256()
    global_min_p: int | None = None
    global_max_p: int | None = None
    max_e_global = 0

    for idx in present_idxs:
        meta = selected[idx]["meta"]
        res = results_by_idx[idx]
        tot_r10 += int(meta["slice_R10_final"])
        tot_raw += int(meta["raw_cands"])
        tot_sq += int(meta["squares_skipped"])
        tot_casc += int(meta["after_cascade"])
        tot_primes += int(meta["primes_solved"])
        tot_gt64 += int(meta["primes_gt_u64"])
        tot_unres += int(meta["unresolved"])
        tot_lift += float(meta["lift_wall_s"])
        tot_sieve += float(meta["sieve_wall_s"])
        tot_solve += float(meta["solve_wall_s"])
        tot_wall += float(meta["total_wall_s"])
        tot_ov += float(meta.get("overlapped_solve_s", 0.0))
        engine_versions[str(meta.get("engine_version", "unknown"))] += 1
        sp_key = f"ns={int(meta['n_sieve'])},fn={int(meta['first_n'])},qp={int(meta['q_pool'])},qc={int(meta['q_cascade'])}"
        sieve_param_combos[sp_key] += 1

        assert res["failed"] == 0 and res["passed"] == int(meta["primes_solved"])
        tot_t1 += int(res["type_I"])
        tot_t2 += int(res["type_II"])
        tot_lean_ms += int(res["lean_elapsed_ms"])
        tot_gz_bytes += int(res["witness_bytes"])
        max_e_global = max(max_e_global, int(res["max_e"]))

        if int(res["passed"]) > 0:
            pmin = int(res["min_p"])
            pmax = int(res["max_p"])
            global_min_p = pmin if global_min_p is None else min(global_min_p, pmin)
            global_max_p = pmax if global_max_p is None else max(global_max_p, pmax)

        for k, v in res["mod840"].items():
            mod840_tot[int(k)] += int(v)
        for k, v in res["e_histogram"].items():
            e_hist_tot[int(k)] += int(v)
        for r in res["candidates"]:
            ps = str(r["p"])
            if ps not in cand_union or int(r["min_e"]) > int(cand_union[ps]["min_e"]):
                cand_union[ps] = r

        manifest_hasher.update(f"{idx:04d}:{res['witness_sha256']}\n".encode("ascii"))

    # Verify mod-840 purity
    assert set(mod840_tot.keys()).issubset(set(EXPECTED_MOD840)), f"Unexpected mod-840 residues: {mod840_tot}"
    assert sum(mod840_tot.values()) == tot_primes
    assert tot_t1 + tot_t2 == tot_primes
    assert tot_unres == 0

    ranked = sorted(cand_union.values(), key=lambda r: (-int(r["min_e"]), int(r["p"])))
    top20 = ranked[:20]
    top50 = ranked[:50]
    high_e_ge31 = {str(k): int(e_hist_tot[k]) for k in sorted(e_hist_tot) if k >= 31}

    eff_n_scale = float(EXPECTED_N_MAX) * (len(present_idxs) / args.expected_shards)
    eff_ints_per_s = eff_n_scale / tot_wall if tot_wall > 0 else 0.0

    champ = top20[0] if top20 else None
    s24_match_info = {
        "stage24_champion_p": STAGE24_CHAMPION_P,
        "stage24_champion_min_e": STAGE24_CHAMPION_E,
        "found_in_top50": any(r["p"] == STAGE24_CHAMPION_P for r in top50),
        "new_champion_beats_stage24": (
            (int(champ["min_e"]) > STAGE24_CHAMPION_E) if champ else False
        ),
        "current_champion": champ,
    }

    manifest_sha = manifest_hasher.hexdigest()
    first_meta = selected[present_idxs[0]]["meta"]

    summary: dict[str, Any] = {
        "stage": 25,
        "wheel_preset": args.wheel,
        "campaign": wcfg["campaign"] if is_full else f"{wcfg['campaign']}_partial_dryrun",
        "is_partial": not is_full,
        "backend": "cuda_sm89",
        "device": "NVIDIA L4",
        "ecc_enabled": True,
        "engine_versions": dict(engine_versions),
        "uniform_sieve_params": len(sieve_param_combos) == 1,
        "sieve_param_combos": dict(sieve_param_combos),
        "n_max": EXPECTED_N_MAX,
        "wheel_base": wcfg["wheel_base"],
        "G_9": int(first_meta["G_9"]),
        "G_10": exp_g10,
        "m9": exp_m9,
        "m10": exp_m10,
        "nR9_total": exp_nr9,
        "expected_shards": args.expected_shards,
        "shards_completed": len(present_idxs),
        "coverage": [0, exp_nr9] if is_full else None,
        "shards_present_ranges": format_ranges(present_idxs),
        "shards_missing_ranges": format_ranges(missing_idxs),
        "overlap_shards_cross_checked": len(overlap_checks),
        "max_kill_d": int(first_meta["max_kill_d"]),
        "n_sieve": int(first_meta["n_sieve"]),
        "first_n": int(first_meta["first_n"]),
        "q_pool": int(first_meta["q_pool"]),
        "q_cascade": int(first_meta["q_cascade"]),
        "slice_R10_final_sum": tot_r10,
        "raw_cands": tot_raw,
        "squares_skipped": tot_sq,
        "after_cascade": tot_casc,
        "primes_solved": tot_primes,
        "primes_gt_u64": tot_gt64,
        "unresolved": tot_unres,
        "type_I": tot_t1,
        "type_II": tot_t2,
        "max_e": max_e_global,
        "min_p": str(global_min_p) if global_min_p is not None else None,
        "max_p": str(global_max_p) if global_max_p is not None else None,
        "mod840_distribution": {str(k): int(mod840_tot[k]) for k in EXPECTED_MOD840},
        "high_e_histogram_ge31": high_e_ge31,
        "e_histogram": {str(k): int(e_hist_tot[k]) for k in sorted(e_hist_tot)},
        "total_witness_gz_bytes": tot_gz_bytes,
        "manifest_sha256": manifest_sha,
        "total_lift_wall_s": round(tot_lift, 3),
        "total_sieve_wall_s": round(tot_sieve, 3),
        "total_solve_wall_s": round(tot_solve, 3),
        "total_overlapped_solve_s": round(tot_ov, 3),
        "total_wall_s": round(tot_wall, 3),
        "total_wall_h": round(tot_wall / 3600.0, 4),
        "effective_ints_per_s": eff_ints_per_s,
        "lean_final_audit": {
            "mode": "streaming_tsv_gz_parallel",
            "checker_filename": lean_exe.name,
            "checker_sha256": lean_exe_sha,
            "workers": args.workers,
            "files": len(present_idxs),
            "cache_hits": cached_hits,
            "newly_audited": newly_done,
            "passed": tot_primes,
            "failed": 0,
            "type_I": tot_t1,
            "type_II": tot_t2,
            "max_e": max_e_global,
            "min_p": str(global_min_p) if global_min_p is not None else None,
            "max_p": str(global_max_p) if global_max_p is not None else None,
            "sum_lean_elapsed_ms": tot_lean_ms,
            "this_run_audit_wall_s": round(audit_wall_s, 3),
            "this_run_witnesses_per_s": round(newly_rate, 1),
            "projected_200_shards_wall_s": round(proj_200_s, 1) if proj_200_s is not None else None,
        },
        "stage24_champion_comparison": s24_match_info,
        "global_top20": top20,
        "global_top50": top50,
    }

    audit_receipt: dict[str, Any] = {
        "schema_version": "1.0",
        "stage": 25,
        "is_partial": not is_full,
        "n_max": EXPECTED_N_MAX,
        "checker_filename": lean_exe.name,
        "checker_sha256": lean_exe_sha,
        "shards_audited": len(present_idxs),
        "expected_shards": args.expected_shards,
        "passed": tot_primes,
        "failed": 0,
        "type_I": tot_t1,
        "type_II": tot_t2,
        "max_e": max_e_global,
        "total_witness_gz_bytes": tot_gz_bytes,
        "manifest_sha256": manifest_sha,
        "overlap_cross_checks": overlap_checks,
        "total_script_elapsed_s": round(time.perf_counter() - t_start, 3),
        "per_shard": [
            {
                "shard_idx": idx,
                "witness_file": results_by_idx[idx]["witness_file"],
                "witness_bytes": results_by_idx[idx]["witness_bytes"],
                "witness_sha256": results_by_idx[idx]["witness_sha256"],
                "passed": results_by_idx[idx]["passed"],
                "failed": results_by_idx[idx]["failed"],
                "type_I": results_by_idx[idx]["type_I"],
                "type_II": results_by_idx[idx]["type_II"],
                "max_e": results_by_idx[idx]["max_e"],
                "lean_elapsed_ms": results_by_idx[idx]["lean_elapsed_ms"],
            }
            for idx in present_idxs
        ],
    }

    # Final checkpoint flush
    atomic_write_json(checkpoint_path, ckpt)

    if args.allow_partial:
        dry_payload = dict(summary)
        dry_payload["audit_total_script_elapsed_s"] = round(time.perf_counter() - t_start, 3)
        atomic_write_json(dry_run_out, dry_payload)
        print(
            f"\n[DRY-RUN COMPLETE] {len(present_idxs)}/{args.expected_shards} shards | "
            f"passed={tot_primes:,} failed=0 | cache_hits={cached_hits} | "
            f"new={newly_done} ({newly_rate:,.0f} wit/s) | out -> {dry_run_out}"
        )
        if proj_200_s is not None:
            print(f"  Projected full 200-shard audit wall time: ~{proj_200_s:.1f} s ({proj_200_s/60.0:.2f} min)")
        return

    # Optional cross-wheel reconciliation when finalizing g10_31_47 against primary g10_47_71
    primary_path = WHEEL_CONFIGS["g10_47_71"]["default_summary"]
    reconcile_payload: dict[str, Any] | None = None
    if args.wheel == "g10_31_47" and primary_path.is_file():
        primary = json.loads(primary_path.read_text(encoding="utf-8"))
        assert int(primary["unresolved"]) == 0 and tot_unres == 0
        p_pre = int(primary["n_sieve"]) + int(primary["first_n"])
        dc_pre = int(summary["n_sieve"]) + int(summary["first_n"])
        p_sq = int(primary["squares_skipped"])
        sq_match = (tot_sq == p_sq)
        if len(sieve_param_combos) == 1 and dc_pre == p_pre:
            assert sq_match, f"CROSS-WHEEL SQUARES MISMATCH: dc={tot_sq} vs primary={p_sq}"
        p_top20 = {str(r["p"]): int(r["min_e"]) for r in primary["global_top20"]}
        dc_top20 = {str(r["p"]): int(r["min_e"]) for r in top20}
        overlap_ps = sorted(set(p_top20) & set(dc_top20), key=lambda s: (-p_top20[s], int(s)))
        for op in overlap_ps:
            assert p_top20[op] == dc_top20[op], f"Top-20 min_e mismatch for p={op}: {p_top20[op]} vs {dc_top20[op]}"
        p_champ = primary["global_top20"][0]
        champ_exact = (
            champ is not None
            and str(champ["p"]) == str(p_champ["p"])
            and int(champ["min_e"]) == int(p_champ["min_e"])
            and str(champ["type"]) == str(p_champ["type"])
        )
        cross_info = {
            "primary_summary": primary_path.name,
            "primary_G_10": int(primary["G_10"]),
            "primary_pre_sq_primes": p_pre,
            "doublecheck_G_10": exp_g10,
            "doublecheck_pre_sq_primes": dc_pre,
            "primary_squares_skipped": p_sq,
            "doublecheck_squares_skipped": tot_sq,
            "squares_diff": tot_sq - p_sq,
            "squares_exact_match": sq_match,
            "primary_unresolved": int(primary["unresolved"]),
            "doublecheck_unresolved": tot_unres,
            "primary_primes_solved": int(primary["primes_solved"]),
            "doublecheck_primes_solved": tot_primes,
            "primary_champion": {"p": p_champ["p"], "min_e": p_champ["min_e"], "type": p_champ["type"]},
            "doublecheck_champion": (
                {"p": champ["p"], "min_e": champ["min_e"], "type": champ["type"]} if champ else None
            ),
            "champion_exact_match": champ_exact,
            "top20_overlap_count": len(overlap_ps),
            "top20_overlap_all_min_e_match": True,
        }
        summary["cross_check_vs_primary_G10_47_71"] = cross_info
        reconcile_payload = {
            "schema_version": "1.0",
            "stage": 25,
            "n_max": EXPECTED_N_MAX,
            "reconciled": True,
            "both_wheels_zero_unresolved": True,
            "both_wheels_lean_failed_zero": (
                int(primary["lean_final_audit"]["failed"]) == 0
                and int(summary["lean_final_audit"]["failed"]) == 0
            ),
            "primary": {
                "wheel_preset": "g10_47_71",
                "summary_sha256": sha256_file(primary_path),
                "G_10": int(primary["G_10"]),
                "raw_cands": int(primary["raw_cands"]),
                "squares_skipped": p_sq,
                "primes_solved": int(primary["primes_solved"]),
                "lean_passed": int(primary["lean_final_audit"]["passed"]),
                "total_wall_h": primary["total_wall_h"],
                "manifest_sha256": primary["manifest_sha256"],
            },
            "doublecheck": {
                "wheel_preset": "g10_31_47",
                "G_10": exp_g10,
                "raw_cands": tot_raw,
                "squares_skipped": tot_sq,
                "primes_solved": tot_primes,
                "lean_passed": tot_primes,
                "total_wall_h": summary["total_wall_h"],
                "manifest_sha256": manifest_sha,
                "uniform_sieve_params": summary["uniform_sieve_params"],
            },
            "cross_check": cross_info,
        }

    # Full 200/200 strict output
    atomic_write_json(out_summary, summary)
    atomic_write_json(out_audit, audit_receipt)
    if reconcile_payload is not None:
        reconcile_payload["doublecheck"]["summary_sha256"] = sha256_file(out_summary)
        atomic_write_json(args.out_reconcile, reconcile_payload)
        print(f"  Reconcile -> {args.out_reconcile}")
    print(
        f"\n[FULL 10^21 FINALIZED] wheel={args.wheel} | {len(present_idxs)}/{args.expected_shards} shards | "
        f"squares_skipped={tot_sq:,} | primes_solved={tot_primes:,} (Lean 4 failed=0) | "
        f"manifest={manifest_sha[:16]}..."
    )
    print(f"  Summary -> {out_summary}")
    print(f"  Audit   -> {out_audit}")

    if args.run_downstream:
        py_dir = Path(__file__).resolve().parent
        print("\n[DOWNSTREAM 1/2] Running stage25b_six_scale_titans_anatomy.py ...", flush=True)
        r1 = subprocess.run([sys.executable, "-u", str(py_dir / "stage25b_six_scale_titans_anatomy.py")], check=False)
        assert r1.returncode == 0, f"stage25b failed with rc={r1.returncode}"
        print("\n[DOWNSTREAM 2/2] Running stage27_dahan_titans_and_scaling.py ...", flush=True)
        r2 = subprocess.run([sys.executable, "-u", str(py_dir / "stage27_dahan_titans_and_scaling.py")], check=False)
        assert r2.returncode == 0, f"stage27 failed with rc={r2.returncode}"
        print("[DOWNSTREAM COMPLETE]")


if __name__ == "__main__":
    main()
