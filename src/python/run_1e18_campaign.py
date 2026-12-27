"""Resumable Shard Orchestrator for Stage 14 G_8 10^16 / 10^17 / 10^18 Verification Campaigns.

Usage:
  python run_1e18_campaign.py --target 1e18 --wheel wheel_G8_31.bin --shards 200 --q-sieve 260 --q-cascade 8000 --resume
"""

from __future__ import annotations

import argparse
import json
import struct
import subprocess
import time
from pathlib import Path
from typing import Any

from es_paths import resolve_exe, resolve_shards_dir, resolve_wheel


def read_wheel_header(path: Path) -> tuple[int, int, int]:
    with path.open("rb") as fh:
        magic, G, m8, nR = struct.unpack("<QQII", fh.read(24))
    assert magic == 0x4553573847380001, f"Bad wheel magic: {hex(magic)}"
    return G, m8, nR


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--target", type=str, default="1e18")
    ap.add_argument("--wheel", type=str, default="wheel_G8_29.bin")
    ap.add_argument("--shards", type=int, default=200)
    ap.add_argument("--q-sieve", type=int, default=380)
    ap.add_argument("--q-cascade", type=int, default=8000)
    ap.add_argument("--resume", action="store_true")
    ap.add_argument("--exe", type=str, default=None)
    ap.add_argument("--state-dir", type=str, default="campaign_shards")
    args = ap.parse_args()

    lab = Path(__file__).resolve().parent
    exe = resolve_exe("stage14_g8_1e18_engine", override=args.exe, script_dir=lab)
    wheel = resolve_wheel(args.wheel, script_dir=lab)
    n_max = int(float(args.target))
    G, m8, nR = read_wheel_header(wheel)

    sdir = resolve_shards_dir(f"{args.target}_m{m8}", args.state_dir)
    sdir.mkdir(parents=True, exist_ok=True)
    state_file = sdir / "campaign_state.json"

    state: dict[str, Any] = {"n_max": n_max, "m8": m8, "G": G, "nR": nR, "shards": args.shards, "done": {}}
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
        cmd = [str(exe), "--run", str(n_max), str(wheel), str(args.q_sieve), str(args.q_cascade), str(r0), str(r1), str(out_json)]
        print(f"[shard {sid+1:3d}/{args.shards}] [{r0},{r1}) running...", flush=True)
        proc = subprocess.run(cmd, cwd=str(lab), check=False)
        if proc.returncode != 0:
            raise SystemExit(f"FATAL: shard {sid} exited {proc.returncode} (unresolved or error!)")
        res = json.loads(out_json.read_text(encoding="utf-8"))
        assert res["unresolved"] == 0, f"UNRESOLVED in shard {sid}!"
        state["done"][key] = {
            "r0": r0, "r1": r1, "wall_s": res["wall_s"],
            "raw_cands": res["raw_cands"], "squares_skipped": res["squares_skipped"],
            "primes_solved": res["primes_solved"], "top_survivors": res["top_survivors"][:5],
        }
        state_file.write_text(json.dumps(state, indent=2), encoding="utf-8")
        done_n = len(state["done"])
        avg_s = sum(v["wall_s"] for v in state["done"].values()) / done_n
        eta_h = (avg_s * (args.shards - done_n)) / 3600.0
        print(f"  done {done_n}/{args.shards} | shard={res['wall_s']:.2f}s | primes={res['primes_solved']} | ETA={eta_h:.2f} h", flush=True)

    tot_p = sum(v["primes_solved"] for v in state["done"].values())
    tot_w = sum(v["wall_s"] for v in state["done"].values())
    print(f"CAMPAIGN COMPLETE: n_max={n_max} unresolved=0 total_primes={tot_p} total_wall={tot_w:.1f}s (session={time.perf_counter()-t_all:.1f}s)")


if __name__ == "__main__":
    main()
