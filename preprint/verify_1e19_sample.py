"""Standalone zero-dependency Python 3 spot-check verifier for the 10^19--10^21
Erdos-Straus conjecture campaigns (uses Python standard library only).

Checks:
  1. All 20 global Top-20 post-cascade survivors from the G_9(47) 10^19 run.
  2. Top-3 unbounded Type-I overrides from the joint (e_I, e_II) anatomy.
  3. Random sample of N Mordell-24 primes p == 1 (mod 24) in [5*10^18, 10^19],
     solved from scratch via pure-Python Brent Pollard's rho + exact divisor DP.
  4. Top-10 unbounded 10^20 survivors (incl. > 2^64) + 50 random primes in [5*10^19, 10^20].
  5. Top-10 post-cascade 10^21 dual-wheel union survivors (G_10(47,71) U G_10(31,47))
     + 20 random primes in [5*10^20, 10^21].

Usage:
  python verify_1e19_sample.py --samples 200 --seed 2026
"""

from __future__ import annotations

import argparse
import math
import random
import time

MR_BASES_12 = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
MORDELL_840 = {1, 121, 169, 289, 361, 529}
N_MAX = 10**19

# Format: (p, type, e, a, b, c, d)
GLOBAL_TOP20_1E19 = [
    (5454042427651032121, "II", 95, 2, 746935503, 7862479, 912736509),
    (5618943199295121721, "II", 87, 2, 253257595339, 2911006843, 2773334),
    (7667626571138220241, "II", 83, 1, 17269429214275271, 208065412220184, 111),
    (9560176581630264529, "II", 83, 1, 1395238847289881, 16810106593854, 1713),
    (4302920402363842081, "II", 79, 2, 1408023691872985, 17823084707253, 382),
    (4951916106735743209, "II", 79, 168509, 77991721, 989370, 94198),
    (7210151012885908201, "II", 79, 5, 44314, 561, 8135296986151),
    (7281743641460370289, "II", 79, 1, 140033531566545584, 1772576348943615, 13),
    (8130744563612099881, "II", 79, 19, 106983481100159210, 1354221279748851, 1),
    (8260784906154684121, "II", 79, 2, 4975, 63, 207557409702379),
    (8639560137533097529, "II", 79, 1342, 874373, 11085, 1840697347),
    (9738415891309542649, "II", 79, 1, 36181, 458, 67289571123722),
    (9937800054818433121, "II", 79, 1, 110853561204025, 1403209635494, 22412),
    (3937675341317564401, "II", 75, 7, 26692496993, 355899960, 5268569),
    (5664924102736072729, "II", 75, 7, 2003155623315443, 26708741644206, 101),
    (3777212084596825081, "II", 71, 1, 39345959214550262, 554168439641553, 24),
    (4133780346419755201, "II", 71, 1, 1301568119149797, 18331945340138, 794),
    (4262562961146853609, "II", 71, 1, 9712719569495, 136798867176, 109716),
    (4551840759992264281, "II", 71, 44108, 1433300320927, 20187329085, 18),
    (4695852751410388681, "II", 71, 1, 679682, 9573, 1727224184034),
]

TOP3_UNBOUNDED_TYPE_I = [
    (5454042427651032121, "I", 19, 1, 165931255, 8733224, 156129124265),
    (5618943199295121721, "I", 15, 1, 129579407280914, 8638627152061, 162611),
    (7667626571138220241, "I", 11, 1, 121951059, 11086460, 172905206757),
]

# Top 10 true unbounded joint (Type I + II) survivors <= 10^20 (Stage 21)
GLOBAL_TOP10_1E20 = [
    (93111194519588931841, "II", 71, 1, 4848163, 68284, 4801364688006),
    (235691283578362921, "I", 59, 1, 632696035107, 10723661612, 5494655),
    (24618534766372816201, "II", 59, 3, 158371572929, 2684263948, 12953995),
    (48797031179494761601, "II", 59, 3766797, 810264935, 13797148, 3997),
    (64617688621552717561, "II", 59, 57, 94470305002270055, 1601191610207968, 3),
    (95967157370280984841, "II", 59, 1, 35543391618622587, 602430366417332, 675),
    (22631801496585817561, "I", 55, 1, 19594941790696744, 356271668921759, 15881),
    (48946965195035569561, "I", 55, 2, 42109373, 765625, 7991341635884),
    (78197293527520273681, "I", 55, 170611, 312674, 8787, 20155594951),
    (1137144589028115529, "I", 51, 563, 862765, 16928, 29848668341),
]

# Top 10 post-cascade 10^21 dual-wheel union survivors (Stage 25: G_10(47,71) U G_10(31,47), q_cascade=16,000, incl. > 2^64)
GLOBAL_TOP10_1E21 = [
    (804131519032507436521, "II", 59, 57777, 81667927837, 1384203146, 42605),
    (279351422333603217361, "I", 55, 331, 134309, 2448, 86401339551766),
    (361099811947950300289, "I", 55, 1, 177928849, 3235070, 27905100506126),
    (649523044604088079681, "I", 55, 1871, 231999636109, 4218175236, 20574826),
    (1137144589028115529, "I", 51, 563, 862765, 16928, 29848668341),
    (11193579786109855369, "II", 51, 8569, 11219, 388, 29108827805),
    (21531033777838403569, "I", 51, 5, 1584404954407, 31066763812, 34652843),
    (56584907533225722121, "II", 51, 1, 515303, 10104, 27452250197081),
    (102614186604652830409, "II", 51, 2137, 4136003, 81140, 2902431965),
    (327728055210558546769, "II", 51, 1, 100530078285447407, 1971178005597008, 815),
]


def is_prime_64(n: int) -> bool:
    """Deterministic Miller-Rabin for all n < 3.186e23 (Sorenson-Webster 2017)."""
    if n < 2:
        return False
    for b in MR_BASES_12:
        if n == b:
            return True
        if n % b == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES_12:
        if a >= n:
            break
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def verify_es(p: int, x: int, y: int, z: int) -> bool:
    return x > 0 and y > 0 and z > 0 and 4 * x * y * z == p * (x * y + x * z + y * z)


def reconstruct_xyz(p: int, typ: str, e: int, a: int, b: int, c: int, d: int) -> tuple[int, int, int]:
    assert a > 0 and b > 0 and c > 0 and d > 0 and e > 0
    assert a + b == c * e
    if typ == "I":
        assert 4 * a * b * d == p * e + 1
        return (d * c * a, d * c * b, p * a * b * d)
    assert typ == "II" and 4 * a * b * d == p + e
    return (d * a * b, p * d * c * a, p * d * c * b)


def _pollard_brent(n: int, c_seed: int = 1) -> int:
    if (n & 1) == 0:
        return 2
    y = 2 % n
    c = (c_seed % (n - 1)) or 1
    m, r, q, g, x, ys = 128, 1, 1, 1, 0, 0
    while g == 1:
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        k = 0
        while k < r and g == 1:
            ys = y
            for _ in range(min(m, r - k)):
                y = (y * y + c) % n
                q = (q * abs(x - y)) % n
            g = math.gcd(q, n)
            k += m
        r <<= 1
    if g == n:
        while True:
            ys = (ys * ys + c) % n
            g = math.gcd(abs(x - ys), n)
            if g > 1:
                break
    return g


def factor_int(n: int) -> dict[int, int]:
    facs: dict[int, int] = {}
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        while n % sp == 0:
            facs[sp] = facs.get(sp, 0) + 1
            n //= sp
    d = 53
    while d * d <= n and d <= 1000:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 2
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime_64(m):
            facs[m] = facs.get(m, 0) + 1
            continue
        g = m
        seed = 1
        while g == m:
            g = _pollard_brent(m, seed)
            seed += 1
        stack.append(g)
        stack.append(m // g)
    return facs


def find_ab_mod_e(M: int, e: int) -> tuple[int, int] | None:
    """Exact coprime-ratio DP over (Z/eZ)* with witness backtracking:
    finds (a, b) with a, b > 0, a*b | M, and (a + b) % e == 0, or None.
    Requires gcd(M, e) == 1 (guaranteed in solve_es_prime for prime p > max_e)
    and M < 3.186e23 (for deterministic is_prime_64 inside factor_int).
    """
    fac = factor_int(M)
    # Map residue r in (Z/eZ)* -> (a_rep, b_rep) achieving a_rep / b_rep == r (mod e)
    # Only include prime factors coprime to e (always holds for Type I; holds for
    # Type II whenever prime p > e, so gcd(M, e) = 1).
    states: dict[int, tuple[int, int]] = {1: (1, 1)}
    target = e - 1
    for ell, ex in sorted(fac.items()):
        if math.gcd(ell, e) != 1:
            continue
        lm = ell % e
        li = pow(lm, -1, e)
        new_states: dict[int, tuple[int, int]] = {}
        # Positive powers on a: a*ell^j, b
        pf, pb = 1, 1
        pow_l = 1
        for j in range(1, ex + 1):
            pow_l *= ell
            pf = (pf * lm) % e
            pb = (pb * li) % e
            for r, (ar, br) in states.items():
                rf = (r * pf) % e
                if rf == target:
                    return (ar * pow_l, br)
                if rf not in states and rf not in new_states:
                    new_states[rf] = (ar * pow_l, br)
                rb = (r * pb) % e
                if rb == target:
                    return (ar, br * pow_l)
                if rb not in states and rb not in new_states:
                    new_states[rb] = (ar, br * pow_l)
        states.update(new_states)
    return None


def solve_es_prime(p: int, max_e: int = 400) -> tuple[str, int, int, int, int, int]:
    """Solve 4/p = 1/x + 1/y + 1/z by scanning e = 3, 7, 11, ... on Type II & I."""
    for e in range(3, max_e, 4):
        # Type II: 4abd = p + e
        K = (p + e) // 4
        if (p + e) % 4 == 0:
            hit = find_ab_mod_e(K, e)
            if hit is not None:
                a, b = hit
                if K % (a * b) == 0 and (a + b) % e == 0:
                    return ("II", e, a, b, (a + b) // e, K // (a * b))
        # Type I: 4abd = p*e + 1
        if (p * e + 1) % 4 == 0:
            M = (p * e + 1) // 4
            hit = find_ab_mod_e(M, e)
            if hit is not None:
                a, b = hit
                if M % (a * b) == 0 and (a + b) % e == 0:
                    return ("I", e, a, b, (a + b) // e, M // (a * b))
    raise RuntimeError(f"No solution found for p={p} with e < {max_e}")


def sample_primes_1mod24_range(lo: int, hi: int, n: int, seed: int) -> list[int]:
    rng = random.Random(seed)
    primes: list[int] = []
    seen: set[int] = set()
    # Reserve last 10% for dense tail near 10^19
    n_tail = max(1, n // 10)
    tail_lo = hi - 10**6
    while len(primes) < n:
        start = rng.randint(tail_lo, hi - 1000) if len(primes) >= n - n_tail else rng.randint(lo, hi - 1000)
        rem = start % 24
        cand = start + ((1 - rem) % 24)
        while cand <= hi:
            if cand not in seen and is_prime_64(cand):
                seen.add(cand)
                primes.append(cand)
                break
            cand += 24
    return primes


def main() -> None:
    ap = argparse.ArgumentParser(description="Standalone 10^19--10^21 Erdos-Straus spot-check verifier.")
    ap.add_argument("--samples", type=int, default=200, help="Number of random Mordell-24 primes in [5e18, 1e19]")
    ap.add_argument("--seed", type=int, default=2026, help="PRNG seed for reproducibility")
    args = ap.parse_args()

    t0 = time.perf_counter()

    # 1. Verify embedded Top-20 global survivors
    for p, typ, e, a, b, c, d in GLOBAL_TOP20_1E19:
        assert p <= N_MAX and is_prime_64(p) and (p % 840 in MORDELL_840), f"Bad prime {p}"
        x, y, z = reconstruct_xyz(p, typ, e, a, b, c, d)
        assert verify_es(p, x, y, z), f"Witness failed for {p}"

    # 2. Verify Top-3 unbounded Type-I overrides
    for p, typ, e, a, b, c, d in TOP3_UNBOUNDED_TYPE_I:
        assert p <= N_MAX and is_prime_64(p) and (p % 840 in MORDELL_840), f"Bad prime {p}"
        x, y, z = reconstruct_xyz(p, typ, e, a, b, c, d)
        assert verify_es(p, x, y, z), f"Type-I override failed for {p}"

    # 3. Independently solve & verify N random Mordell-24 primes in [5e18, 1e19]
    ps = sample_primes_1mod24_range(5 * 10**18, N_MAX, args.samples, args.seed)
    t_cnt = {"I": 0, "II": 0}
    max_e_seen = 0
    for p in ps:
        typ, e, a, b, c, d = solve_es_prime(p)
        x, y, z = reconstruct_xyz(p, typ, e, a, b, c, d)
        assert verify_es(p, x, y, z), f"Solver witness failed for {p}"
        t_cnt[typ] += 1
        if e > max_e_seen:
            max_e_seen = e

    # 4. Verify embedded Top-10 global 10^20 survivors (Stage 21, incl. > 2^64)
    for p, typ, e, a, b, c, d in GLOBAL_TOP10_1E20:
        assert p <= 10**20 and is_prime_64(p) and (p % 840 in MORDELL_840), f"Bad 10^20 prime {p}"
        x, y, z = reconstruct_xyz(p, typ, e, a, b, c, d)
        assert verify_es(p, x, y, z), f"10^20 Top-10 witness failed for {p}"

    # 5. Independently solve & verify 50 random Mordell-24 primes in [5e19, 1e20]
    ps20 = sample_primes_1mod24_range(5 * 10**19, 10**20, 50, args.seed + 1)
    t20_cnt = {"I": 0, "II": 0}
    max_e20 = 0
    for p in ps20:
        typ, e, a, b, c, d = solve_es_prime(p)
        x, y, z = reconstruct_xyz(p, typ, e, a, b, c, d)
        assert verify_es(p, x, y, z), f"10^20 solver witness failed for {p}"
        t20_cnt[typ] += 1
        if e > max_e20:
            max_e20 = e

    # 6. Verify embedded Top-10 global 10^21 dual-wheel union survivors (Stage 25, G_10(47,71) U G_10(31,47), incl. > 2^64)
    for p, typ, e, a, b, c, d in GLOBAL_TOP10_1E21:
        assert p <= 10**21 and is_prime_64(p) and (p % 840 in MORDELL_840), f"Bad 10^21 prime {p}"
        x, y, z = reconstruct_xyz(p, typ, e, a, b, c, d)
        assert verify_es(p, x, y, z), f"10^21 Top-10 witness failed for {p}"

    # 7. Independently solve & verify 20 random Mordell-24 primes in [5e20, 1e21]
    ps21 = sample_primes_1mod24_range(5 * 10**20, 10**21, 20, args.seed + 2)
    t21_cnt = {"I": 0, "II": 0}
    max_e21 = 0
    for p in ps21:
        typ, e, a, b, c, d = solve_es_prime(p)
        x, y, z = reconstruct_xyz(p, typ, e, a, b, c, d)
        assert verify_es(p, x, y, z), f"10^21 solver witness failed for {p}"
        t21_cnt[typ] += 1
        if e > max_e21:
            max_e21 = e

    elapsed = time.perf_counter() - t0
    print(f"GLOBAL_TOP20_1E19     : {len(GLOBAL_TOP20_1E19)}/{len(GLOBAL_TOP20_1E19)} PASS (0 failures)")
    print(f"TOP3_UNBOUNDED_TYPE_I : {len(TOP3_UNBOUNDED_TYPE_I)}/{len(TOP3_UNBOUNDED_TYPE_I)} PASS (0 failures)")
    print(f"RANDOM_SLICE_1E19     : {len(ps)}/{len(ps)} PASS (II={t_cnt['II']}, I={t_cnt['I']}, max_e={max_e_seen}, seed={args.seed})")
    print(f"GLOBAL_TOP10_1E20     : {len(GLOBAL_TOP10_1E20)}/{len(GLOBAL_TOP10_1E20)} PASS (0 failures)")
    print(f"RANDOM_SLICE_1E20     : {len(ps20)}/{len(ps20)} PASS (II={t20_cnt['II']}, I={t20_cnt['I']}, max_e={max_e20}, seed={args.seed + 1})")
    print(f"GLOBAL_TOP10_1E21     : {len(GLOBAL_TOP10_1E21)}/{len(GLOBAL_TOP10_1E21)} PASS (0 failures)")
    print(f"RANDOM_SLICE_1E21     : {len(ps21)}/{len(ps21)} PASS (II={t21_cnt['II']}, I={t21_cnt['I']}, max_e={max_e21}, seed={args.seed + 2})")
    print(f"ELAPSED               : {elapsed:.2f}s")


if __name__ == "__main__":
    main()
