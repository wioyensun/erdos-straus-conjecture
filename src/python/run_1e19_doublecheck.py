"""Phase 3 (Item 3): Resumable 200-Shard Orchestrator for Independent Full 10^19 Double-Check
using stage18_hardened_1e19_engine.exe + independent wheel_G9_31.bin + 100% Witness TSV Dump.

Usage:
  python -u run_1e19_doublecheck.py --resume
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

from es_paths import resolve_exe, resolve_shards_dir, resolve_wheel


def read_wheel_header(path: Path) -> tuple[int, int, int]:
    with path.open("rb") as fh:
        magic, G, m_last, nR = struct.unpack("<QQII", fh.read(24))
    assert magic == 0x4553573847380001, f"Bad wheel magic: {hex(magic)}"
    return G, m_last, nR


def atomic_write_json(path: Path, data: dict[str, Any]) -> None:
    tmp = path.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(data, indent=2), encoding="utf-8")
    os.replace(tmp, path)


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", type=str, default="1e19")
    ap.add_argument("--wheel", type=str, default="wheel_G9_31.bin")
    ap.add_argument("--shards", type=int, default=200)
    ap.add_argument("--n-sieve", type=int, default=56)
    ap.add_argument("--q-pool", type=int, default=800)
    ap.add_argument("--q-cascade", type=int, default=8000)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--exe", type=str, default=None)
    ap.add_argument("--state-dir", type=str, default="campaign_shards")
    args = ap.parse_args()

    lab = Path(__file__).resolve().parent
    exe = resolve_exe("stage18_hardened_1e19_engine", override=args.exe, script_dir=lab)
    wheel = resolve_wheel(args.wheel, script_dir=lab)
    n_max = int(Decimal(args.target))
    assert 0 < n_max < (1 << 64)
    G, m_last, nR = read_wheel_header(wheel)

    sdir = resolve_shards_dir(f"{args.target}_g9_m{m_last}_doublecheck", args.state_dir)
    sdir.mkdir(parents=True, exist_ok=True)
    state_file = sdir / "campaign_state.json"

    state: dict[str, Any] = {
        "n_max": n_max,
        "wheel": args.wheel,
        "m_last": m_last,
        "G": G,
        "nR": nR,
        "shards": args.shards,
        "n_sieve": args.n_sieve,
        "q_pool": args.q_pool,
        "q_cascade": args.q_cascade,
        "done": {},
    }
    if args.resume and state_file.exists():
        state = json.loads(state_file.read_text(encoding="utf-8"))

    per = (nR + args.shards - 1) // args.shards
    t_all = time.perf_counter()

    for sid in range(args.shards):
        key = str(sid)
        if key in state["done"]:
            continue
        r0 = sid * per
        r1 = min(nR, (sid + 1) * per)
        if r0 >= r1:
            continue
        out_json = sdir / f"shard_{sid:04d}.json"
        out_tsv = sdir / f"witnesses_{sid:04d}.tsv"
        cmd = [
            str(exe), "--run",
            str(n_max), str(wheel),
            str(args.n_sieve), str(args.q_pool), str(args.q_cascade),
            str(r0), str(r1), str(out_json), str(out_tsv),
        ]
        print(f"[shard {sid+1:3d}/{args.shards}] [{r0},{r1}) running...", flush=True)
        proc = subprocess.run(cmd, cwd=str(lab), check=False)
        if proc.returncode != 0:
            raise SystemExit(f"FATAL: shard {sid} exited {proc.returncode}!")
        res = json.loads(out_json.read_text(encoding="utf-8"))
        assert res["unresolved"] == 0, f"UNRESOLVED in shard {sid}!"
        state["done"][key] = {
            "r0": r0, "r1": r1,
            "wall_s": res["wall_s"],
            "precompute_s": res.get("precompute_s", 0.0),
            "raw_cands": res["raw_cands"],
            "squares_skipped": res["squares_skipped"],
            "after_cascade": res["after_cascade"],
            "primes_solved": res["primes_solved"],
            "top_survivors": res["top_survivors"][:5],
        }
        atomic_write_json(state_file, state)
        done_n = len(state["done"])
        avg_s = sum(v["wall_s"] for v in state["done"].values()) / done_n
        eta_h = (avg_s * (args.shards - done_n)) / 3600.0
        rate = float(res.get("ints_per_s", 0.0))
        print(
            f"  done {done_n}/{args.shards} | shard={res['wall_s']:.2f}s | rate={rate:.3e} | "
            f"primes={res['primes_solved']} | ETA={eta_h:.2f} h",
            flush=True,
        )

    tot_p = sum(v["primes_solved"] for v in state["done"].values())
    tot_w = sum(v["wall_s"] for v in state["done"].values())
    tot_pre = sum(v.get("precompute_s", 0.0) for v in state["done"].values())
    print(
        f"DOUBLE-CHECK COMPLETE: n_max={n_max} unresolved=0 total_primes={tot_p} "
        f"total_wall={tot_w:.1f}s precompute={tot_pre:.1f}s (session={time.perf_counter()-t_all:.1f}s)",
        flush=True,
    )


if __name__ == "__main__":
    main()
