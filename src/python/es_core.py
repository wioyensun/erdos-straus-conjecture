"""Core exact solvers and CRT adversarial prime breeder for the Erdős–Straus conjecture.

For odd prime p, 4/p = 1/x + 1/y + 1/z has positive integer solutions iff there exist
positive integers a, b, c, d, e with c*e = a + b satisfying either:
  Type I : 4*a*b*d = p*e + 1   ->  (x, y, z) = (d*c*a, d*c*b, p*a*b*d)
  Type II: 4*a*b*d = p + e     ->  (x, y, z) = (d*a*b, p*d*c*a, p*d*c*b)

Equivalent divisor-in-residue-class reformulation for Type II:
  (c, d) -> N = 4*d*c^2*p + 1 has a divisor u ≡ -1 (mod 4*c*d).
"""

from __future__ import annotations

import math
import random
from collections import defaultdict
from typing import Any

from sympy import factorint, isprime, legendre_symbol, primerange
from sympy.ntheory.modular import crt

MORDELL_840: list[int] = [1, 121, 169, 289, 361, 529]


def verify_es(p: int, x: int, y: int, z: int) -> bool:
    """Exact integer verification of 4/p = 1/x + 1/y + 1/z with positive integers."""
    return (
        x > 0
        and y > 0
        and z > 0
        and 4 * x * y * z == p * (x * y + x * z + y * z)
    )


def _generate_divisors_from_factors(
    factors: dict[int, int], max_divisors: int = 50000
) -> tuple[list[int], bool]:
    """Generate divisors from a prime factorization dict, capping at max_divisors."""
    total = 1
    for exp in factors.values():
        total *= exp + 1
    truncated = total > max_divisors

    divs = [1]
    for prime, exp in factors.items():
        new_divs: list[int] = []
        p_pow = 1
        for _ in range(exp + 1):
            for d in divs:
                new_divs.append(d * p_pow)
                if truncated and len(new_divs) >= max_divisors:
                    return new_divs, True
            p_pow *= prime
        divs = new_divs
    return divs, truncated


def _is_completely_factored(factors: dict[int, int]) -> bool:
    return all(isprime(q) for q in factors)


def find_divisor_pair_mod_e(
    M: int,
    e: int,
    max_divisors: int = 50000,
    factor_limit: int | None = None,
) -> tuple[int, int, int, int] | None:
    """Find (a, b, d, c) with a*b*d = M, a+b = c*e, a <= b, or None."""
    if factor_limit is not None:
        factors = factorint(M, limit=factor_limit)
        if not _is_completely_factored(factors):
            return None
    else:
        factors = factorint(M)

    divs, _ = _generate_divisors_from_factors(factors, max_divisors=max_divisors)
    buckets: dict[int, list[int]] = defaultdict(list)
    for d in divs:
        buckets[d % e].append(d)

    for r in range(e // 2 + 1):
        list_a = buckets.get(r)
        if not list_a:
            continue
        comp = (e - r) % e
        list_b = buckets.get(comp)
        if not list_b:
            continue

        if r == comp:
            list_a.sort()
            n_a = len(list_a)
            for i in range(n_a):
                a = list_a[i]
                q = M // a
                for j in range(i, n_a):
                    b = list_a[j]
                    if b > q:
                        break
                    if q % b == 0:
                        d_val = q // b
                        c_val = (a + b) // e
                        return (a, b, d_val, c_val)
        else:
            list_a.sort()
            list_b.sort()
            for a in list_a:
                q = M // a
                for b in list_b:
                    if b > q:
                        break
                    if q % b == 0:
                        a0, b0 = (a, b) if a <= b else (b, a)
                        d_val = q // b
                        c_val = (a0 + b0) // e
                        return (a0, b0, d_val, c_val)
    return None


def solve_type1_by_e(
    p: int,
    e_max: int = 400,
    factor_limit: int | None = None,
    max_divisors: int = 50000,
) -> dict[str, Any] | None:
    """Scan Type I: 4*a*b*d = p*e + 1 with e | (a+b)."""
    # For odd prime p, e must make p*e + 1 divisible by 4.
    start = 3 if (3 * p + 1) % 4 == 0 else 1
    for e in range(start, e_max + 1, 4):
        M_e = (p * e + 1) // 4
        if M_e <= 0:
            continue
        hit = find_divisor_pair_mod_e(
            M_e, e, max_divisors=max_divisors, factor_limit=factor_limit
        )
        if hit is not None:
            a, b, d, c = hit
            x = d * c * a
            y = d * c * b
            z = p * a * b * d
            assert verify_es(p, x, y, z), f"Type I verify failed for p={p}, e={e}"
            return {
                "type": "I",
                "e": int(e),
                "a": int(a),
                "b": int(b),
                "c": int(c),
                "d": int(d),
                "x": int(x),
                "y": int(y),
                "z": int(z),
            }
    return None


def solve_type2_by_e(
    p: int,
    e_max: int = 400,
    factor_limit: int | None = None,
    max_divisors: int = 50000,
) -> dict[str, Any] | None:
    """Scan Type II: 4*a*b*d = p + e with e | (a+b)."""
    start = 3 if (p + 3) % 4 == 0 else 1
    for e in range(start, e_max + 1, 4):
        K_e = (p + e) // 4
        if K_e <= 0:
            continue
        hit = find_divisor_pair_mod_e(
            K_e, e, max_divisors=max_divisors, factor_limit=factor_limit
        )
        if hit is not None:
            a, b, d, c = hit
            x = d * a * b
            y = p * d * c * a
            z = p * d * c * b
            assert verify_es(p, x, y, z), f"Type II verify failed for p={p}, e={e}"
            return {
                "type": "II",
                "e": int(e),
                "a": int(a),
                "b": int(b),
                "c": int(c),
                "d": int(d),
                "x": int(x),
                "y": int(y),
                "z": int(z),
            }
    return None


def _find_divisor_congruent_dp(
    factors: dict[int, int], M: int, target: int
) -> int | None:
    """Find any divisor u of product(factors) with u % M == target via residue DP."""
    dp: dict[int, int] = {1 % M: 1}
    if (1 % M) == target:
        return 1
    for prime, exp in factors.items():
        new_dp = dict(dp)
        p_pow = 1
        for _ in range(1, exp + 1):
            p_pow *= prime
            pm = p_pow % M
            for r, val in dp.items():
                nr = (r * pm) % M
                if nr not in new_dp:
                    cand = val * p_pow
                    if nr == target:
                        return cand
                    new_dp[nr] = cand
        dp = new_dp
    return dp.get(target)


def solve_type2_by_cd(
    p: int,
    cd_max: int = 60,
    factor_limit: int | None = None,
    max_divisors: int = 5000,
) -> dict[str, Any] | None:
    """Scan Type II via (c, d) ordering: N = 4*d*c^2*p + 1 has u | N, u ≡ -1 (mod 4*c*d)."""
    pairs: list[tuple[int, int]] = []
    for prod in range(1, cd_max + 1):
        for c in range(1, prod + 1):
            if prod % c == 0:
                d = prod // c
                pairs.append((c, d))
    pairs.sort(key=lambda t: (t[0] * t[1], t[0]))

    for c, d in pairs:
        M = 4 * c * d
        N = 4 * d * c * c * p + 1
        if factor_limit is not None:
            factors = factorint(N, limit=factor_limit)
            if not _is_completely_factored(factors):
                continue
        else:
            factors = factorint(N)

        total_divs = 1
        for exp in factors.values():
            total_divs *= exp + 1

        target = M - 1
        u_hit: int | None = None
        if total_divs <= max_divisors:
            divs, _ = _generate_divisors_from_factors(factors, max_divisors=max_divisors)
            limit = math.isqrt(N)
            # Prefer smaller divisor u <= sqrt(N) for canonical reporting
            for u in sorted(divs):
                if u > limit:
                    break
                if u % M == target:
                    u_hit = u
                    break
        else:
            u_hit = _find_divisor_congruent_dp(factors, M, target)

        if u_hit is not None:
            v_hit = N // u_hit
            u, v = (u_hit, v_hit) if u_hit <= v_hit else (v_hit, u_hit)
            assert (u + 1) % M == 0 and (v + 1) % M == 0
            a = (u + 1) // M
            b = (v + 1) // M
            x = d * a * b
            y = p * d * c * a
            z = p * d * c * b
            e = 4 * a * b * d - p
            assert verify_es(p, x, y, z), (
                f"Type II_cd verify failed for p={p}, c={c}, d={d}"
            )
            return {
                "type": "II_cd",
                "c": int(c),
                "d": int(d),
                "a": int(a),
                "b": int(b),
                "u": int(u),
                "v": int(v),
                "N": int(N),
                "M": int(M),
                "e": int(e),
                "x": int(x),
                "y": int(y),
                "z": int(z),
            }
    return None


def _select_crt_primes(scale: int, q_max: int, headroom: int = 20) -> list[int]:
    """Select odd primes 11 <= q <= q_max whose product with 840 stays <= scale // headroom."""
    primes: list[int] = []
    mod = 840
    cap = max(840, scale // headroom)
    for q in primerange(11, q_max + 1):
        if mod * q <= cap:
            primes.append(int(q))
            mod *= int(q)
        else:
            break
    return primes


def breed_baseline_primes(scale: int, count: int, seed: int = 42) -> list[int]:
    """Harvest random primes p ≡ 1 (mod 24) in [scale, 2*scale]."""
    rng = random.Random(seed)
    out: list[int] = []
    seen: set[int] = set()
    lo = scale
    hi = 2 * scale
    while len(out) < count:
        cand = rng.randrange(lo, hi)
        cand += (1 - cand) % 24
        if cand >= hi:
            continue
        if cand not in seen and isprime(cand):
            seen.add(cand)
            out.append(int(cand))
    return out


def breed_all_qr_primes(
    scale: int,
    count: int,
    q_max: int = 37,
    seed: int = 42,
    include_one_mod_M: bool = True,
) -> tuple[list[int], dict[str, Any]]:
    """Breed Mordell-840 all-QR primes p near scale using CRT.

    Returns (primes, metadata).
    """
    rng = random.Random(seed)
    crt_primes = _select_crt_primes(scale, q_max, headroom=10)
    moduli = [840] + crt_primes
    M = math.prod(moduli)
    qrs = {
        q: [r for r in range(1, q) if legendre_symbol(r, q) == 1]
        for q in crt_primes
    }

    out: list[int] = []
    seen: set[int] = set()
    one_mod_M_count = 0

    # Dedicated sub-batch with p ≡ 1 (mod M) when scale leaves room for search.
    if include_one_mod_M and scale // M >= 50:
        n_special = max(1, count // 5)
        k_start = (scale - 1 + M - 1) // M
        k_end = (3 * scale - 1) // M
        k = k_start
        while len(out) < n_special and k <= k_end:
            cand = 1 + k * M
            if cand not in seen and isprime(cand):
                seen.add(cand)
                out.append(int(cand))
                one_mod_M_count += 1
            k += 1

    # Random QR residue choices stitched via CRT.
    attempts = 0
    hi = max(2 * scale, scale + 200 * M)
    while len(out) < count and attempts < count * 5000:
        attempts += 1
        r840 = rng.choice(MORDELL_840)
        rems = [r840] + [rng.choice(qrs[q]) for q in crt_primes]
        r_total, _ = crt(moduli, rems)
        r_total = int(r_total)
        k_lo = max(0, (scale - r_total + M - 1) // M)
        k_hi = max(k_lo + 1, (hi - r_total) // M)
        k = rng.randint(k_lo, k_hi)
        cand = r_total + k * M
        if cand > 2 and cand not in seen and isprime(cand):
            seen.add(cand)
            out.append(int(cand))

    meta = {
        "q_max_requested": q_max,
        "crt_primes": crt_primes,
        "modulus": str(M),
        "modulus_digits": len(str(M)),
        "one_mod_M_count": one_mod_M_count,
    }
    return out, meta


def surviving_killer_residues(q: int) -> tuple[list[int], str]:
    """Compute residues r (mod q) that are QR and block small Type I/II triggers."""
    qrs = [r for r in range(1, q) if legendre_symbol(r, q) == 1]

    # Collect (c, d) with 4*c*d <= q + 1 (Type II triggers require q ≡ -1 mod 4cd).
    t2_pairs: list[tuple[int, int]] = []
    t1_pairs: list[tuple[int, int]] = []
    max_cd = (q + 1) // 4
    for prod in range(1, max_cd + 1):
        M_cd = 4 * prod
        for c in range(1, prod + 1):
            if prod % c == 0:
                d = prod // c
                if q % M_cd == M_cd - 1:
                    t2_pairs.append((c, d))
                t1_pairs.append((c, d))

    def is_blocked_t2(r: int) -> bool:
        for c, d in t2_pairs:
            if (4 * d * c * c * r + 1) % q == 0:
                return True
        return False

    def is_blocked_t1(r: int) -> bool:
        for c, d in t1_pairs:
            M_cd = 4 * c * d
            if q % M_cd == ((-r) % M_cd):
                if (r * r + 4 * d * c * c) % q == 0:
                    return True
        return False

    def is_blocked_shift_e(r: int) -> bool:
        for e in (3, 7, 11, 15):
            if (r + e) % q == 0:
                return True
        return False

    # Priority: QR + block T2 + block T1 + block shift-e
    s_all = [
        r for r in qrs
        if not is_blocked_t2(r) and not is_blocked_t1(r) and not is_blocked_shift_e(r)
    ]
    if s_all:
        return s_all, "qr+t2+t1+e"

    # Drop shift-e if empty
    s_t12 = [r for r in qrs if not is_blocked_t2(r) and not is_blocked_t1(r)]
    if s_t12:
        return s_t12, "qr+t2+t1"

    # Drop T1 if empty
    s_t2 = [r for r in qrs if not is_blocked_t2(r)]
    if s_t2:
        return s_t2, "qr+t2"

    # Drop T2, keep shift-e
    s_e = [r for r in qrs if not is_blocked_shift_e(r)]
    if s_e:
        return s_e, "qr+e"

    return qrs, "qr_only"


def breed_filter_killer_primes(
    scale: int, count: int, q_max: int = 43, seed: int = 42
) -> tuple[list[int], dict[str, Any]]:
    """Breed adversarial Filter-Killer primes blocking QR + small-prime T1/T2 triggers."""
    rng = random.Random(seed)
    crt_primes = _select_crt_primes(scale, q_max, headroom=10)
    moduli = [840] + crt_primes
    M = math.prod(moduli)

    allowed: dict[int, list[int]] = {}
    modes: dict[int, str] = {}
    for q in crt_primes:
        res_list, mode = surviving_killer_residues(q)
        allowed[q] = res_list
        modes[q] = mode

    out: list[int] = []
    seen: set[int] = set()
    attempts = 0
    hi = max(2 * scale, scale + 200 * M)
    while len(out) < count and attempts < count * 5000:
        attempts += 1
        r840 = rng.choice(MORDELL_840)
        rems = [r840] + [rng.choice(allowed[q]) for q in crt_primes]
        r_total, _ = crt(moduli, rems)
        r_total = int(r_total)
        k_lo = max(0, (scale - r_total + M - 1) // M)
        k_hi = max(k_lo + 1, (hi - r_total) // M)
        k = rng.randint(k_lo, k_hi)
        cand = r_total + k * M
        if cand > 2 and cand not in seen and isprime(cand):
            seen.add(cand)
            out.append(int(cand))

    meta = {
        "q_max_requested": q_max,
        "crt_primes": crt_primes,
        "modulus": str(M),
        "modulus_digits": len(str(M)),
        "residue_counts": {str(q): len(allowed[q]) for q in crt_primes},
        "filter_modes": {str(q): modes[q] for q in crt_primes},
    }
    return out, meta


if __name__ == "__main__":
    # Quick sanity check on p = 73
    s1 = solve_type1_by_e(73, e_max=100)
    s2 = solve_type2_by_e(73, e_max=100)
    scd = solve_type2_by_cd(73, cd_max=20)
    print("p=73 Type I   :", s1)
    print("p=73 Type II  :", s2)
    print("p=73 Type IIcd:", scd)
    assert s2 is not None and verify_es(73, s2["x"], s2["y"], s2["z"])
    assert scd is not None and verify_es(73, scd["x"], scd["y"], scd["z"])
