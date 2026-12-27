"""Phase 3 (Item 3): Independent Arbitrary-Precision Python/gmpy2 Verification of
100% of ALL ~530,000+ dumped witnesses from the G_9(31) 10^19 double-check campaign,
plus cross-comparison against Stage 15 (G_9(47)) 10^19 results.
"""

from __future__ import annotations

import argparse
import json
import time
from collections import Counter
from pathlib import Path

import gmpy2

from es_paths import SHARDS_DIR, data_dir


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--shards-dir", type=str, default=None)
    args = ap.parse_args()

    t0 = time.perf_counter()
    lab = data_dir(Path(__file__).resolve().parent)
    sdir = Path(args.shards_dir) if args.shards_dir else (SHARDS_DIR / "1e19_g9_m31_doublecheck")
    s15 = json.loads((lab / "stage15_1e19_full_summary.json").read_text(encoding="utf-8"))

    shard_files = sorted(sdir.glob("shard_*.json"))
    assert len(shard_files) == 200, f"Expected 200 shard JSONs, got {len(shard_files)}"
    shards = [json.loads(p.read_text(encoding="utf-8")) for p in shard_files]
    shards.sort(key=lambda s: s["r_start"])

    expected_r = 0
    n_R = 31626086
    G9_31 = 802241960520
    n_max = 10**19
    tot_raw = tot_sq = tot_casc = tot_primes = tot_unres = 0
    tot_wall = tot_pre = 0.0
    peak_rate = 0.0
    by_p_top = {}

    for idx, s in enumerate(shards):
        assert s["n_max"] == n_max and s["m_last"] == 31 and s["G"] == G9_31 and s["n_R"] == n_R
        assert s["r_start"] == expected_r, f"gap/overlap at shard {idx}"
        assert s["r_end"] > s["r_start"] and s["unresolved"] == 0
        expected_r = s["r_end"]
        tot_raw += s["raw_cands"]
        tot_sq += s["squares_skipped"]
        tot_casc += s["after_cascade"]
        tot_primes += s["primes_solved"]
        tot_unres += s["unresolved"]
        tot_wall += s["wall_s"]
        tot_pre += s.get("precompute_s", 0.0)
        peak_rate = max(peak_rate, float(s.get("ints_per_s", 0.0)))
        for row in s.get("top_survivors", []):
            p = int(row["p"])
            if p not in by_p_top or int(row["min_e"]) > int(by_p_top[p]["min_e"]):
                by_p_top[p] = row
    assert expected_r == n_R

    # Verify 100% of ALL dumped witnesses across all 200 TSV files!
    tsv_files = sorted(sdir.glob("witnesses_*.tsv"))
    assert len(tsv_files) == 200, f"Expected 200 witness TSVs, got {len(tsv_files)}"

    s15_top20_set = {int(r["p"]): r for r in s15["global_top20"]}
    s15_overlap_ok = 0
    s15_overlap_ps = []
    tot_verified = 0
    type_counts = Counter()

    for tf in tsv_files:
        with tf.open("r", encoding="utf-8") as fh:
            hdr = fh.readline().strip()
            assert hdr == "p\te\ttype\ta\tb\tc\td", f"Bad header in {tf}"
            for line in fh:
                ps, es, t, a_s, b_s, c_s, d_s = line.strip().split("\t")
                p, e, a, b, c, d = int(ps), int(es), int(a_s), int(b_s), int(c_s), int(d_s)
                assert p <= n_max and gmpy2.is_prime(p), f"Bad prime {p} in {tf}"
                assert p % 840 in {1, 121, 169, 289, 361, 529}
                assert a > 0 and b > 0 and c > 0 and d > 0 and e > 0
                assert a + b == c * e
                if t == "I":
                    assert 4 * a * b * d == p * e + 1
                    x, y, z = c * b * d, c * a * d, p * a * b * d
                else:
                    assert 4 * a * b * d == p + e
                    x, y, z = a * b * d, p * c * a * d, p * c * b * d
                assert 4 * x * y * z == p * (x * y + x * z + y * z)
                tot_verified += 1
                type_counts[t] += 1
                if p in s15_top20_set:
                    s15_overlap_ok += 1
                    s15_overlap_ps.append(p)
                    assert int(s15_top20_set[p]["min_e"]) == e, f"min_e mismatch for overlap p={p}"

    assert tot_verified == tot_primes, f"Witness count {tot_verified} != primes_solved {tot_primes}"

    all_top = sorted(by_p_top.values(), key=lambda r: (-int(r["min_e"]), int(r["p"])))[:20]
    eff_rate = n_max / tot_wall
    summary = {
        "n_max": n_max,
        "wheel": "wheel_G9_31.bin",
        "G_9": G9_31,
        "m_last": 31,
        "n_R": n_R,
        "mean_gap": round(G9_31 / n_R, 4),
        "shards_completed": 200,
        "coverage": [0, expected_r],
        "raw_cands": tot_raw,
        "squares_skipped": tot_sq,
        "after_cascade": tot_casc,
        "primes_solved": tot_primes,
        "witnesses_python_verified": tot_verified,
        "witness_verification_failures": 0,
        "witness_type_counts": dict(type_counts),
        "unresolved": tot_unres,
        "total_wall_s": round(tot_wall, 4),
        "total_wall_h": round(tot_wall / 3600.0, 4),
        "total_precompute_s": round(tot_pre, 4),
        "effective_ints_per_s": eff_rate,
        "peak_shard_ints_per_s": peak_rate,
        "stage15_top20_overlap_count": s15_overlap_ok,
        "stage15_top20_overlap_primes": [str(p) for p in sorted(s15_overlap_ps)],
        "global_top20": all_top,
        "verify_elapsed_s": round(time.perf_counter() - t0, 2),
    }
    out = lab / "stage18_1e19_doublecheck_summary.json"
    out.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"DOUBLE-CHECK FULL VERIFICATION OK: 200/200 shards, [0, {expected_r}), unresolved=0")
    print(f"100% WITNESS VERIFICATION: {tot_verified:,}/{tot_primes:,} PASSED (0 failures!) | types={dict(type_counts)}")
    print(f"Stage 15 (G_9(47)) Top 20 overlap in G_9(31) survivors: {s15_overlap_ok}/20 EXACT min_e match!")
    print(f"Wall={tot_wall:.1f}s ({tot_wall/3600:.3f} h) | avg={eff_rate:.3e} ints/s | peak={peak_rate:.3e} ints/s")
    print(f"Saved -> {out} ({time.perf_counter() - t0:.1f} s)")


if __name__ == "__main__":
    main()
