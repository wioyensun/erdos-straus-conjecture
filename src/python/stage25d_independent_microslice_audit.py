#!/usr/bin/env python3
"""Stage 25D: Zero-Code-Sharing Pure-Python/gmpy2 Independent Micro-Interval Audit.

Independently enumerates every prime p == 1 (mod 24) inside deterministic
micro-intervals in [10^20, 10^21] using ONLY Python stdlib + gmpy2 (zero shared
code with any C/CUDA engine, zero .bin wheel loading, zero imports from es_core
or es_paths), and verifies complete partition coverage against:
  1. Lean-verified Salez (2014) prime-filter certificates (5 <= q <= 16,000,
     69,860 certs from archive_runtime/audit_prime_filters_16000_certs.tsv)
  2. Lean-verified composite wheel-divisor certificates (d | G_10/24, d <= 10^6,
     from archive_runtime/audit_all_wheels_1m_certs.tsv + data/audit_composite_certs.tsv)
  3. Surviving witness files (witnesses_XXXX.tsv or witnesses_XXXX.tsv.gz) for each audited wheel.

Every surviving witness in the intervals is independently checked for:
  - primality (gmpy2.is_prime, BPSW) and p == 1 (mod 24)
  - exact Type I / Type II parametric equations and positive (x, y, z)
  - exact cleared-denominator identity 4*x*y*z == p*(x*y + x*z + y*z)
  - escape from ALL Lean-verified prime-filter and wheel-applicable composite certs

Usage:
  Tonight (primary wheel G_10(47, 71) only):
    python -u src/python/stage25d_independent_microslice_audit.py --wheels g10_47_71 --workers 16

  Tomorrow (both orthogonal wheels after G_10(31, 47) completes):
    python -u src/python/stage25d_independent_microslice_audit.py --wheels g10_47_71,g10_31_47 --workers 16
  Extracted Release archives (plain .tsv):
    python -u src/python/stage25d_independent_microslice_audit.py --wheels g10_47_71,g10_31_47 \
      --certs-dir <dir> --g10-47-71-dir <dir> --g10-31-47-dir <dir> --out <report.json>
"""

from __future__ import annotations

import argparse
import bisect
import gzip
import hashlib
import json
import os
import random
import re
import time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any

import gmpy2

REPO_ROOT = Path(__file__).resolve().parents[2]
N_MIN = 10**20
N_MAX = 10**21
EXPECTED_SHARDS = 200

PRIME_CERT_REL = "archive_runtime/audit_prime_filters_16000_certs.tsv"
PRIME_CERT_SHA256 = "da45f3f346ed6b0f4365cbbf515ec1604b250b6277ed65f74225e1809a0214a5"
PRIME_CERT_COUNT = 69860

WHEEL_50M_REL = "archive_runtime/audit_all_wheels_50m_certs.tsv"
WHEEL_50M_AUDIT_REL = "data/stage25_all_wheels_50m_cert_audit.json"
WHEEL_CERT_REL = "archive_runtime/audit_all_wheels_1m_certs.tsv"
WHEEL_CERT_SHA256 = "5b9968be0d2095c256a4079c4cbc22f13ce93e4ac375794fef8db9f91097d871"
WHEEL_CERT_COUNT = 206233

LEGACY_CERT_REL = "data/audit_composite_certs.tsv"
SUMMARY_G10_47_71_REL = "data/stage25_1e21_full_summary.json"
SUMMARY_G10_31_47_REL = "data/stage25_1e21_doublecheck_g10_31_47_summary.json"

WHEELS: dict[str, dict[str, Any]] = {
    "g10_47_71": {
        "label": "G_10(47, 71)",
        "G_10": 86357465234040,
        "dirs": [
            "archive_runtime/cuda_l4_lab/s25_1e21_w1_forward",
            "archive_runtime/cuda_l4_lab/s25_1e21_w2_reverse",
        ],
    },
    "g10_31_47": {
        "label": "G_10(31, 47)",
        "G_10": 37705372144440,
        "dirs": [
            "archive_runtime/cuda_l4_lab/s25_1e21_dc_g10_m31_47_part1",
            "archive_runtime/cuda_l4_lab/s25_1e21_dc_g10_m31_47_part2",
            "archive_runtime/cuda_l4_lab/s25_1e21_g10_m31_47",
        ],
    },
}

WIT_RE = re.compile(r"^witnesses_(\d+)\.tsv(?:\.gz)?$")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        while True:
            chunk = f.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def atomic_write_json(path: Path, data: dict[str, Any]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    os.replace(tmp, path)


def load_cert_map(path: Path, expected_sha256: str | None = None, expected_count: int | None = None) -> tuple[dict[int, frozenset[int]], int, str]:
    digest = sha256_file(path)
    if expected_sha256 is not None and digest != expected_sha256:
        raise ValueError(f"SHA-256 mismatch for {path.name}: got {digest}, expected {expected_sha256}")
    by_mod: dict[int, set[int]] = {}
    count = 0
    with path.open("r", encoding="utf-8") as f:
        header = f.readline().strip().split("\t")
        if header[:2] != ["d", "rem"]:
            raise ValueError(f"Unexpected header in {path.name}: {header}")
        for line in f:
            line = line.strip()
            if not line:
                continue
            parts = line.split("\t")
            d = int(parts[0])
            rem = int(parts[1])
            if not (0 < d and 0 <= rem < d):
                raise ValueError(f"Vacuous cert entry in {path.name}: d={d}, rem={rem}")
            by_mod.setdefault(d, set()).add(rem)
            count += 1
    if expected_count is not None and count != expected_count:
        raise ValueError(f"Cert count mismatch for {path.name}: got {count}, expected {expected_count}")
    return ({d: frozenset(rems) for d, rems in by_mod.items()}, count, digest)


def build_slices(random_slices: int, random_width: int, survivor_slices: int, survivor_width: int, seed: int) -> list[dict[str, Any]]:
    rng = random.Random(seed)
    slices: list[dict[str, Any]] = []
    used: list[tuple[int, int]] = []

    def overlaps(lo: int, hi: int) -> bool:
        return any(not (hi < a or lo > b) for a, b in used)

    # Cohort 1: deterministic uniform random intervals in [10^20, 10^21]
    attempts = 0
    while len(slices) < random_slices:
        attempts += 1
        if attempts > 10000:
            raise RuntimeError("Failed to sample non-overlapping random slices")
        lo = rng.randint(N_MIN, N_MAX - random_width)
        hi = lo + random_width - 1
        if overlaps(lo, hi):
            continue
        used.append((lo, hi))
        slices.append({
            "id": f"R{len(slices) + 1:02d}",
            "cohort": "random",
            "lo": lo,
            "hi": hi,
            "width": random_width,
            "center_p": None,
            "center_min_e": None,
        })

    # Cohort 2: intervals centered on Top-20 global_top50 union survivors in [10^20, 10^21]
    if survivor_slices > 0:
        dedup: dict[str, dict[str, Any]] = {}
        for rel in (SUMMARY_G10_47_71_REL, SUMMARY_G10_31_47_REL):
            sp = REPO_ROOT / rel
            if not sp.is_file():
                continue
            sdata = json.loads(sp.read_text(encoding="utf-8"))
            for r in sdata.get("global_top50", sdata.get("global_top20", [])):
                if N_MIN <= int(r["p"]) <= N_MAX:
                    ps = str(r["p"])
                    if ps not in dedup or int(r["min_e"]) > int(dedup[ps]["min_e"]):
                        dedup[ps] = r
        cands = sorted(dedup.values(), key=lambda r: (-int(r["min_e"]), int(r["p"])))
        if len(cands) < survivor_slices:
            raise RuntimeError(f"Need {survivor_slices} survivors in [10^20, 10^21], found {len(cands)}")
        half = survivor_width // 2
        for idx, rec in enumerate(cands[:survivor_slices], 1):
            cp = int(rec["p"])
            lo = max(N_MIN, cp - half)
            hi = min(N_MAX, lo + survivor_width - 1)
            slices.append({
                "id": f"S{idx:02d}",
                "cohort": "survivor_centered",
                "lo": lo,
                "hi": hi,
                "width": hi - lo + 1,
                "center_p": str(cp),
                "center_min_e": int(rec["min_e"]),
            })
    return slices


def discover_witness_files(dirs: list[Path | str], expected_shards: int) -> list[tuple[int, Path]]:
    found: dict[int, Path] = {}
    for entry in dirs:
        d = Path(entry)
        if not d.is_absolute():
            d = REPO_ROOT / d
        if not d.is_dir():
            continue
        for p in sorted(d.iterdir()):
            m = WIT_RE.match(p.name)
            if m and p.stat().st_size > 0:
                idx = int(m.group(1))
                prev = found.get(idx)
                # Prefer .tsv.gz if both compressed and uncompressed shards exist for the same index.
                if prev is None or (p.suffix == ".gz" and prev.suffix != ".gz"):
                    found[idx] = p
    if len(found) != expected_shards:
        missing = sorted(set(range(expected_shards)) - set(found.keys()))
        raise RuntimeError(f"Expected {expected_shards} witness shards in {[str(x) for x in dirs]}, found {len(found)}; missing={missing[:10]}")
    return sorted(found.items())


def _scan_one_witness_file(path: Path, starts: list[int], ends: list[int]) -> dict[int, tuple[int, str, int, int, int, int]]:
    hits: dict[int, tuple[int, str, int, int, int, int]] = {}
    lo_min = starts[0]
    hi_max = ends[-1]
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", encoding="utf-8") as f:
        header = f.readline()
        if not header:
            return hits
        for line in f:
            if not line:
                continue
            tab1 = line.find("\t")
            if tab1 <= 0:
                continue
            p = int(line[:tab1])
            if p < lo_min or p > hi_max:
                continue
            idx = bisect.bisect_right(starts, p) - 1
            if idx >= 0 and p <= ends[idx]:
                parts = line.rstrip("\r\n").split("\t")
                # p, e, type, a, b, c, d
                hits[p] = (
                    int(parts[1]),
                    parts[2],
                    int(parts[3]),
                    int(parts[4]),
                    int(parts[5]),
                    int(parts[6]),
                )
    return hits


def load_interval_witnesses(files: list[tuple[int, Path]], slices: list[dict[str, Any]], workers: int) -> dict[int, tuple[int, str, int, int, int, int]]:
    # Merge intervals into disjoint sorted ranges for fast bisect lookup.
    raw = sorted((s["lo"], s["hi"]) for s in slices)
    merged: list[tuple[int, int]] = []
    for lo, hi in raw:
        if merged and lo <= merged[-1][1] + 1:
            merged[-1] = (merged[-1][0], max(merged[-1][1], hi))
        else:
            merged.append((lo, hi))
    starts = [a for a, _ in merged]
    ends = [b for _, b in merged]

    combined: dict[int, tuple[int, str, int, int, int, int]] = {}
    with ThreadPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(_scan_one_witness_file, p, starts, ends) for _, p in files]
        for fut in as_completed(futs):
            part = fut.result()
            if part:
                combined.update(part)
    return combined


def verify_witness_exact(p: int, wit: tuple[int, str, int, int, int, int]) -> tuple[bool, str]:
    e, kind, a, b, c, d = wit
    if e <= 0 or a <= 0 or b <= 0 or c <= 0 or d <= 0:
        return False, "non_positive_param"
    if a + b != c * e:
        return False, "a_plus_b_ne_ce"
    if kind == "I":
        if 4 * a * b * d != p * e + 1:
            return False, "typeI_eq_fail"
        x, y, z = d * c * a, d * c * b, p * a * b * d
    elif kind == "II":
        if 4 * a * b * d != p + e:
            return False, "typeII_eq_fail"
        x, y, z = d * a * b, p * d * c * a, p * d * c * b
    else:
        return False, f"unknown_type_{kind}"
    if x <= 0 or y <= 0 or z <= 0:
        return False, "non_positive_xyz"
    if 4 * x * y * z != p * (x * y + x * z + y * z):
        return False, "egyptian_identity_fail"
    return True, "ok"


# Global worker state populated once per process on Windows spawn.
_G_PRIME_CERTS: list[tuple[int, frozenset[int]]] = []
_G_WHEEL_CERTS: dict[str, list[tuple[int, frozenset[int]]]] = {}


def _init_worker(prime_certs: list[tuple[int, frozenset[int]]], wheel_certs: dict[str, list[tuple[int, frozenset[int]]]]) -> None:
    global _G_PRIME_CERTS, _G_WHEEL_CERTS
    _G_PRIME_CERTS = prime_certs
    _G_WHEEL_CERTS = wheel_certs


def _audit_one_slice(args: tuple[dict[str, Any], list[str], dict[str, dict[int, tuple[int, str, int, int, int, int]]]]) -> dict[str, Any]:
    sl, wheel_names, wheel_slice_wits = args
    lo, hi = sl["lo"], sl["hi"]

    # Zero-code-sharing independent enumeration of ALL primes p == 1 (mod 24) in [lo, hi].
    primes_total = 0
    primes_1mod24 = 0
    visited_1mod24_set: set[int] = set()
    need_visit_check: set[int] = set()
    for wn in wheel_names:
        need_visit_check.update(wheel_slice_wits[wn].keys())

    per_wheel: dict[str, dict[str, Any]] = {}
    for wn in wheel_names:
        per_wheel[wn] = {
            "survivors_verified": 0,
            "survivor_ps": [],
            "killed_by_lean_prime_cert": 0,
            "killed_by_lean_wheel_cert": 0,
            "witness_invalid": 0,
            "false_survivor_hit_cert": 0,
            "non_prime_witness": 0,
            "unexplained_missed": 0,
            "errors": [],
        }

    p_mpz = gmpy2.next_prime(lo - 1)
    while p_mpz <= hi:
        primes_total += 1
        p = int(p_mpz)
        if p % 24 == 1:
            primes_1mod24 += 1
            if p in need_visit_check:
                visited_1mod24_set.add(p)

            prime_hit_q: int | None = None
            for q, rems in _G_PRIME_CERTS:
                if (p % q) in rems:
                    prime_hit_q = q
                    break

            for wn in wheel_names:
                st = per_wheel[wn]
                wit = wheel_slice_wits[wn].get(p)
                if wit is not None:
                    if not bool(gmpy2.is_prime(p)):
                        st["non_prime_witness"] += 1
                        st["errors"].append({"p": str(p), "reason": "gmpy2_not_prime"})
                        continue
                    ok, reason = verify_witness_exact(p, wit)
                    if not ok:
                        st["witness_invalid"] += 1
                        st["errors"].append({"p": str(p), "reason": reason})
                        continue
                    # Confirm survivor escapes ALL Lean-verified prime & wheel certs.
                    if prime_hit_q is not None:
                        st["false_survivor_hit_cert"] += 1
                        st["errors"].append({"p": str(p), "reason": f"survivor_hit_prime_cert_q={prime_hit_q}"})
                        continue
                    wheel_hit_d: int | None = None
                    for d, rems in _G_WHEEL_CERTS[wn]:
                        if (p % d) in rems:
                            wheel_hit_d = d
                            break
                    if wheel_hit_d is not None:
                        st["false_survivor_hit_cert"] += 1
                        st["errors"].append({"p": str(p), "reason": f"survivor_hit_wheel_cert_d={wheel_hit_d}"})
                        continue
                    st["survivors_verified"] += 1
                    st["survivor_ps"].append(str(p))
                else:
                    if prime_hit_q is not None:
                        st["killed_by_lean_prime_cert"] += 1
                        continue
                    wheel_hit_d = None
                    for d, rems in _G_WHEEL_CERTS[wn]:
                        if (p % d) in rems:
                            wheel_hit_d = d
                            break
                    if wheel_hit_d is not None:
                        st["killed_by_lean_wheel_cert"] += 1
                    else:
                        st["unexplained_missed"] += 1
                        st["errors"].append({"p": str(p), "reason": "unexplained_missed"})
        p_mpz = gmpy2.next_prime(p_mpz)

    # Ensure every witness inside [lo, hi] was actually a prime p == 1 (mod 24) visited above.
    for wn in wheel_names:
        st = per_wheel[wn]
        for wp in wheel_slice_wits[wn]:
            if wp not in visited_1mod24_set:
                st["non_prime_witness"] += 1
                st["errors"].append({"p": str(wp), "reason": "witness_not_in_1mod24_prime_enum"})

    return {
        "id": sl["id"],
        "cohort": sl["cohort"],
        "lo": str(lo),
        "hi": str(hi),
        "width": sl["width"],
        "center_p": sl["center_p"],
        "center_min_e": sl["center_min_e"],
        "primes_total": primes_total,
        "primes_1mod24": primes_1mod24,
        "per_wheel": per_wheel,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage 25D independent pure-Python/gmpy2 micro-interval audit")
    ap.add_argument("--wheels", default="g10_47_71", help="Comma-separated wheel keys (e.g. g10_47_71 or g10_47_71,g10_31_47)")
    ap.add_argument("--random-slices", type=int, default=20)
    ap.add_argument("--random-width", type=int, default=2000000)
    ap.add_argument("--survivor-slices", type=int, default=20)
    ap.add_argument("--survivor-width", type=int, default=1000000)
    ap.add_argument("--seed", type=int, default=20261230)
    ap.add_argument("--workers", type=int, default=16)
    ap.add_argument("--certs-dir", default=None, help="Directory containing extracted prime-16k and wheel-50m/1m cert TSVs")
    ap.add_argument("--g10-47-71-dir", default=None, help="Override directory containing G_10(47,71) witness shards (.tsv or .tsv.gz)")
    ap.add_argument("--g10-31-47-dir", default=None, help="Override directory containing G_10(31,47) witness shards (.tsv or .tsv.gz)")
    ap.add_argument("--out", default="data/stage25d_independent_microslice_audit.json")
    args = ap.parse_args()

    t0 = time.perf_counter()
    wheel_names = [w.strip() for w in args.wheels.split(",") if w.strip()]
    for wn in wheel_names:
        if wn not in WHEELS:
            raise ValueError(f"Unknown wheel key: {wn}; valid={sorted(WHEELS)}")

    print(f"=== Stage 25D Independent Micro-Interval Audit | wheels={wheel_names} | seed={args.seed} ===")

    # 1. Load and SHA-256 verify Lean-audited certificate sets.
    certs_override = Path(args.certs_dir) if args.certs_dir else None
    prime_cert_path = (certs_override / Path(PRIME_CERT_REL).name) if certs_override else (REPO_ROOT / PRIME_CERT_REL)
    prime_cert_map, prime_cert_cnt, prime_cert_sha = load_cert_map(
        prime_cert_path, PRIME_CERT_SHA256, PRIME_CERT_COUNT
    )
    prime_certs_sorted = sorted(prime_cert_map.items(), key=lambda kv: kv[0])

    # Prefer exhaustive 50M wheel cert set (G_8->G_9->G_10, 1,101 divisors) when available.
    wheel_50m_path = (certs_override / Path(WHEEL_50M_REL).name) if certs_override else (REPO_ROOT / WHEEL_50M_REL)
    wheel_50m_audit_path = REPO_ROOT / WHEEL_50M_AUDIT_REL
    if wheel_50m_path.is_file() and wheel_50m_audit_path.is_file():
        w50_meta = json.loads(wheel_50m_audit_path.read_text(encoding="utf-8"))
        wheel_cert_rel_used = str(wheel_50m_path) if certs_override else WHEEL_50M_REL
        wheel_cert_map, wheel_cert_cnt, wheel_cert_sha = load_cert_map(
            wheel_50m_path,
            w50_meta["certs_tsv_sha256"],
            int(w50_meta["total_nonzero_certs"]),
        )
    else:
        wheel_1m_path = (certs_override / Path(WHEEL_CERT_REL).name) if certs_override else (REPO_ROOT / WHEEL_CERT_REL)
        wheel_cert_rel_used = str(wheel_1m_path) if certs_override else WHEEL_CERT_REL
        wheel_cert_map, wheel_cert_cnt, wheel_cert_sha = load_cert_map(
            wheel_1m_path, WHEEL_CERT_SHA256, WHEEL_CERT_COUNT
        )
    legacy_cert_map, legacy_cert_cnt, legacy_cert_sha = load_cert_map(
        REPO_ROOT / LEGACY_CERT_REL
    )
    merged_comp_map: dict[int, set[int]] = {}
    for src in (wheel_cert_map, legacy_cert_map):
        for d, rems in src.items():
            merged_comp_map.setdefault(d, set()).update(rems)

    wheel_certs_sorted: dict[str, list[tuple[int, frozenset[int]]]] = {}
    wheel_comp_stats: dict[str, dict[str, int]] = {}
    for wn in wheel_names:
        g10_div24 = WHEELS[wn]["G_10"] // 24
        filtered = sorted(
            ((d, frozenset(rems)) for d, rems in merged_comp_map.items() if g10_div24 % d == 0),
            key=lambda kv: kv[0],
        )
        wheel_certs_sorted[wn] = filtered
        wheel_comp_stats[wn] = {
            "distinct_divisors": len(filtered),
            "total_residue_rules": sum(len(r) for _, r in filtered),
        }
    t_certs = time.perf_counter()
    print(f"[CERTS] prime={prime_cert_cnt} ({len(prime_certs_sorted)} primes) | composite_all={wheel_cert_cnt}+{legacy_cert_cnt} | {t_certs - t0:.2f}s")

    # 2. Build deterministic non-overlapping random + survivor-centered slices.
    slices = build_slices(args.random_slices, args.random_width, args.survivor_slices, args.survivor_width, args.seed)
    total_span = sum(s["width"] for s in slices)
    print(f"[SLICES] total={len(slices)} (random={args.random_slices}x{args.random_width}, survivor={args.survivor_slices}x{args.survivor_width}) | span={total_span:,}")

    # 3. Stream-load witnesses inside target intervals for each wheel.
    dir_overrides = {
        "g10_47_71": [args.g10_47_71_dir] if args.g10_47_71_dir else None,
        "g10_31_47": [args.g10_31_47_dir] if args.g10_31_47_dir else None,
    }
    wheel_wits: dict[str, dict[int, tuple[int, str, int, int, int, int]]] = {}
    for wn in wheel_names:
        tw = time.perf_counter()
        dirs_use = dir_overrides[wn] if dir_overrides[wn] is not None else WHEELS[wn]["dirs"]
        files = discover_witness_files(dirs_use, EXPECTED_SHARDS)
        wmap = load_interval_witnesses(files, slices, args.workers)
        wheel_wits[wn] = wmap
        print(f"[WITS {wn}] shards={len(files)} | hits_in_slices={len(wmap)} | {time.perf_counter() - tw:.2f}s")

    # Prepare per-slice witness subsets for clean IPC.
    tasks: list[tuple[dict[str, Any], list[str], dict[str, dict[int, tuple[int, str, int, int, int, int]]]]] = []
    for sl in slices:
        lo, hi = sl["lo"], sl["hi"]
        sub = {
            wn: {p: wit for p, wit in wheel_wits[wn].items() if lo <= p <= hi}
            for wn in wheel_names
        }
        tasks.append((sl, wheel_names, sub))

    # 4. Run pure-Python/gmpy2 prime enumeration & full partition verification.
    te = time.perf_counter()
    results_by_id: dict[str, dict[str, Any]] = {}
    n_procs = max(1, min(args.workers, len(tasks)))
    with ProcessPoolExecutor(
        max_workers=n_procs,
        initializer=_init_worker,
        initargs=(prime_certs_sorted, wheel_certs_sorted),
    ) as ex:
        futs = [ex.submit(_audit_one_slice, t) for t in tasks]
        for fut in as_completed(futs):
            rec = fut.result()
            results_by_id[rec["id"]] = rec
    slice_results = [results_by_id[s["id"]] for s in slices]
    enum_wall_s = time.perf_counter() - te
    print(f"[ENUM] {len(slice_results)} slices done in {enum_wall_s:.2f}s ({n_procs} procs)")

    # 5. Aggregate totals and cross-wheel comparison.
    total_primes = sum(r["primes_total"] for r in slice_results)
    total_1mod24 = sum(r["primes_1mod24"] for r in slice_results)

    per_wheel_totals: dict[str, dict[str, Any]] = {}
    cohort_totals: dict[str, dict[str, Any]] = {}
    all_passed = True

    for wn in wheel_names:
        agg = {
            "label": WHEELS[wn]["label"],
            "G_10": str(WHEELS[wn]["G_10"]),
            "wheel_cert_coverage": wheel_comp_stats[wn],
            "survivors_verified": 0,
            "killed_by_lean_prime_cert": 0,
            "killed_by_lean_wheel_cert": 0,
            "witness_invalid": 0,
            "false_survivor_hit_cert": 0,
            "non_prime_witness": 0,
            "unexplained_missed": 0,
            "errors_sample": [],
        }
        for r in slice_results:
            pw = r["per_wheel"][wn]
            for k in (
                "survivors_verified",
                "killed_by_lean_prime_cert",
                "killed_by_lean_wheel_cert",
                "witness_invalid",
                "false_survivor_hit_cert",
                "non_prime_witness",
                "unexplained_missed",
            ):
                agg[k] += pw[k]
            if pw["errors"] and len(agg["errors_sample"]) < 20:
                agg["errors_sample"].extend(pw["errors"][: 20 - len(agg["errors_sample"])])
        accounted = agg["survivors_verified"] + agg["killed_by_lean_prime_cert"] + agg["killed_by_lean_wheel_cert"]
        agg["partition_exact"] = (accounted == total_1mod24)
        bad = (
            agg["witness_invalid"]
            + agg["false_survivor_hit_cert"]
            + agg["non_prime_witness"]
            + agg["unexplained_missed"]
        )
        agg["passed"] = (bad == 0 and agg["partition_exact"])
        if not agg["passed"]:
            all_passed = False
        per_wheel_totals[wn] = agg
        print(
            f"[TOTAL {wn}] 1mod24={total_1mod24:,} | surv={agg['survivors_verified']} "
            f"| prime_cert={agg['killed_by_lean_prime_cert']:,} | wheel_cert={agg['killed_by_lean_wheel_cert']} "
            f"| missed={agg['unexplained_missed']} | bad_wit={agg['witness_invalid']} | PASS={agg['passed']}"
        )

    for coh in ("random", "survivor_centered"):
        sub = [r for r in slice_results if r["cohort"] == coh]
        cohort_totals[coh] = {
            "n_slices": len(sub),
            "span": sum(r["width"] for r in sub),
            "primes_total": sum(r["primes_total"] for r in sub),
            "primes_1mod24": sum(r["primes_1mod24"] for r in sub),
            "survivors_by_wheel": {
                wn: sum(r["per_wheel"][wn]["survivors_verified"] for r in sub)
                for wn in wheel_names
            },
            "unexplained_missed_by_wheel": {
                wn: sum(r["per_wheel"][wn]["unexplained_missed"] for r in sub)
                for wn in wheel_names
            },
        }

    cross_wheel: dict[str, Any] | None = None
    if len(wheel_names) >= 2:
        wa, wb = wheel_names[0], wheel_names[1]
        common = 0
        only_a: list[dict[str, str]] = []
        only_b: list[dict[str, str]] = []
        for r in slice_results:
            sa = set(r["per_wheel"][wa]["survivor_ps"])
            sb = set(r["per_wheel"][wb]["survivor_ps"])
            common += len(sa & sb)
            for p_str in sorted(sa - sb, key=int):
                pv = int(p_str)
                reason = "not_killed_by_lean_cert"
                for d, rems in wheel_certs_sorted[wb]:
                    if (pv % d) in rems:
                        reason = f"killed_by_{wb}_wheel_cert_d={d}"
                        break
                only_a.append({"slice": r["id"], "p": p_str, "reason_in_b": reason})
            for p_str in sorted(sb - sa, key=int):
                pv = int(p_str)
                reason = "not_killed_by_lean_cert"
                for d, rems in wheel_certs_sorted[wa]:
                    if (pv % d) in rems:
                        reason = f"killed_by_{wa}_wheel_cert_d={d}"
                        break
                only_b.append({"slice": r["id"], "p": p_str, "reason_in_a": reason})
        cross_wheel = {
            "wheel_a": wa,
            "wheel_b": wb,
            "common_survivors": common,
            "only_in_a_count": len(only_a),
            "only_in_b_count": len(only_b),
            "only_in_a": only_a,
            "only_in_b": only_b,
        }
        print(f"[CROSS {wa} vs {wb}] common={common} | only_{wa}={len(only_a)} | only_{wb}={len(only_b)}")

    total_wall_s = time.perf_counter() - t0
    report: dict[str, Any] = {
        "schema_version": "1.0",
        "stage": "25D",
        "track": "independent_pure_python_gmpy2_microslice_audit",
        "code_sharing_with_c_cuda": False,
        "primality_oracle": f"gmpy2 {gmpy2.version()} next_prime/is_prime (BPSW)",
        "wheels_audited": wheel_names,
        "seed": args.seed,
        "parameters": {
            "random_slices": args.random_slices,
            "random_width": args.random_width,
            "survivor_slices": args.survivor_slices,
            "survivor_width": args.survivor_width,
            "interval_domain": [str(N_MIN), str(N_MAX)],
            "total_span": total_span,
        },
        "certificates": {
            "prime_filters_16000_tsv": PRIME_CERT_REL,
            "prime_filters_16000_sha256": prime_cert_sha,
            "prime_filters_16000_count": prime_cert_cnt,
            "prime_filters_distinct_q": len(prime_certs_sorted),
            "all_wheels_tsv": wheel_cert_rel_used,
            "all_wheels_sha256": wheel_cert_sha,
            "all_wheels_count": wheel_cert_cnt,
            "legacy_composite_tsv": LEGACY_CERT_REL,
            "legacy_composite_sha256": legacy_cert_sha,
            "legacy_composite_count": legacy_cert_cnt,
        },
        "totals": {
            "n_slices": len(slice_results),
            "total_span": total_span,
            "primes_total_enumerated": total_primes,
            "primes_1mod24_enumerated": total_1mod24,
            "enum_wall_s": round(enum_wall_s, 3),
            "total_wall_s": round(total_wall_s, 3),
        },
        "cohort_totals": cohort_totals,
        "per_wheel_totals": per_wheel_totals,
        "cross_wheel_comparison": cross_wheel,
        "passed": all_passed,
        "slices": slice_results,
    }

    out_path = Path(args.out)
    if not out_path.is_absolute():
        out_path = REPO_ROOT / out_path
    atomic_write_json(out_path, report)
    print(f"[DONE] wrote {args.out} | passed={all_passed} | wall={total_wall_s:.2f}s")
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
