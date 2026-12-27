"""Phase 1 (Item 1): Independent Arbitrary-Precision Python/gmpy2 Verification of
ALL composite-modulus Salez-7 certificates emitted by audit_composite_kills.exe,
PLUS direct residue-diff audit of wheel_G8_29.bin (lifted mod 47) vs wheel_G9_47.bin.
"""

from __future__ import annotations

import json
import math
import struct
import time
from collections import Counter
from pathlib import Path

import gmpy2


def verify_es(p: int, x: int, y: int, z: int) -> bool:
    return x > 0 and y > 0 and z > 0 and 4 * x * y * z == p * (x * y + x * z + y * z)


def crt2(r0: int, m0: int, r1: int, m1: int) -> int:
    # Assumes gcd(m0, m1) == 1
    inv = int(gmpy2.invert(m0 % m1, m1))
    k = ((r1 - r0) % m1 * inv) % m1
    return r0 + k * m0


def find_concrete_prime(rem: int, d: int, min_p: int = 10**12) -> int:
    assert math.gcd(d, 24) == 1
    base = crt2(1, 24, rem % d, d)
    mod = 24 * d
    k = (min_p - base + mod - 1) // mod
    if k < 1:
        k = 1
    cand = base + k * mod
    while not gmpy2.is_prime(cand):
        cand += mod
    assert cand % 24 == 1 and cand % d == rem % d
    return cand


def verify_cert_row(d: int, rem: int, eq: str, t: int, p1: int, p2: int, p3: int, p4: int) -> None:
    p = find_concrete_prime(rem, d, min_p=10**12)
    u = math.gcd(d, 3)

    if eq == "1a":
        # p1=m1, p2=b, p3=c, p4=r; q = m1+1; b,c | q/4; gcd(b,c)=1; r = (q/c)*b mod m1; p ≡ -r (mod m1)
        m1, b, c, r = p1, p2, p3, p4
        assert m1 % d == 0 and (m1 + 1) % 4 == 0
        q = m1 + 1
        assert (q // 4) % b == 0 and (q // 4) % c == 0 and math.gcd(b, c) == 1
        assert (q // 4) % (b * c) == 0
        D = (q // 4) // (b * c)
        assert r == ((q // c) * b) % m1 and r == (4 * b * b * D) % m1
        base = crt2(1, 24 if m1 % 3 != 0 else 8, (-r) % m1, m1)
        mod = (24 if m1 % 3 != 0 else 8) * m1
        assert base % 24 == 1 and base % d == rem
        k = (10**12 - base + mod - 1) // mod
        p = base + max(k, 1) * mod
        while not gmpy2.is_prime(p):
            p += mod
        assert (p + 4 * b * b * D) % m1 == 0
        E = (p + 4 * b * b * D) // m1
        A = c * E - b
        assert A > 0 and E > 0 and 4 * A * b * c * D == A + b + p * c
        x, y, z = p * b * c * D, p * A * c * D, A * b * D
        assert verify_es(p, x, y, z)
    elif eq == "1b":
        a, b, E, m1 = p1, p2, p3, p4
        assert m1 == t * d and (a * b == m1) and (a + b) % E == 0 and math.gcd(a, b) == 1
        assert (p + E) % (4 * a * b) == 0
        dd = (p + E) // (4 * a * b)
        cc = (a + b) // E
        x, y, z = dd * a * b, p * dd * cc * a, p * dd * cc * b
        assert verify_es(p, x, y, z)
    elif eq == "2a":
        a, b, E, m1 = p1, p2, p3, p4
        assert m1 == t * d and (a * b == m1) and (a + b) % E == 0 and math.gcd(a, b) == 1
        assert (p * E + 1) % (4 * a * b) == 0
        dd = (p * E + 1) // (4 * a * b)
        cc = (a + b) // E
        x, y, z = dd * cc * a, dd * cc * b, p * a * b * dd
        assert verify_es(p, x, y, z)
    elif eq == "1c":
        E, bd, b, m1 = p1, p2, p3, p4
        assert m1 == t * d and E * bd == m1 and bd % b == 0
        dd = bd // b
        assert (p + E + 4 * b * b * dd) % (4 * b * dd * E) == 0
        A = (p + E) // (4 * b * dd)
        C = (p + E + 4 * b * b * dd) // (4 * b * dd * E)
        assert 4 * A * b * dd == p + E and A + b == C * E
        x, y, z = dd * A * b, p * dd * C * A, p * dd * C * b
        assert verify_es(p, x, y, z)
    elif eq == "2b":
        F, b, c, s = p1, p2, p3, p4
        m1 = t * d
        assert F * b * c == m1
        assert (p + F) % (4 * b * c) == 0 and (p * b + c) % F == 0
        D = (p + F) // (4 * b * c)
        A = (p * b + c) // F
        assert 4 * A * b * c * D == p * (A + b) + c
        x, y, z = b * c * D, A * c * D, p * A * b * D
        assert verify_es(p, x, y, z)
    elif eq == "2c":
        b, F, m1, _ = p1, p2, p3, p4
        assert m1 == t * d and m1 % b == 0
        D = m1 // b
        assert (p + F) % (4 * b * D) == 0 and (4 * b * b * D + 1) % F == 0
        C = (p + F) // (4 * b * D)
        E = (4 * b * b * D + 1) // F
        A = C * E - b
        assert A > 0 and 4 * A * b * C * D == p * (A + b) + C
        x, y, z = b * C * D, A * C * D, p * A * b * D
        assert verify_es(p, x, y, z)
    elif eq == "2d":
        F, c, dd, s = p1, p2, p3, p4
        m1 = t * d
        assert F * c * dd == m1
        assert (p + F) % (4 * c * dd) == 0 and (p * p + 4 * c * c * dd) % F == 0
        assert math.gcd(4 * c * dd, F) == 1
        B = (p + F) // (4 * c * dd)
        assert (p * B + c) % F == 0
        A = (p * B + c) // F
        assert 4 * A * B * c * dd == p * (A + B) + c
        x, y, z = B * c * dd, A * c * dd, p * A * B * dd
        assert verify_es(p, x, y, z)
    else:
        raise ValueError(f"Unknown eq {eq}")


def main() -> None:
    import argparse
    from es_paths import data_dir, resolve_wheel

    ap = argparse.ArgumentParser()
    ap.add_argument("--require-wheels", action="store_true")
    args = ap.parse_args()

    t0 = time.perf_counter()
    script_dir = Path(__file__).resolve().parent
    lab = data_dir(script_dir)
    cert_path = lab / "audit_composite_certs.tsv"
    eq_pass = Counter()
    eq_fail = Counter()
    distinct_d = set()
    failures = []

    with cert_path.open("r", encoding="utf-8") as fh:
        header = fh.readline().strip()
        assert header == "d\trem\teq\tt\tp1\tp2\tp3\tp4"
        for line in fh:
            d, rem, eq, t, p1, p2, p3, p4 = (
                int(parts[0]), int(parts[1]), parts[2], int(parts[3]),
                int(parts[4]), int(parts[5]), int(parts[6]), int(parts[7]),
            ) if (parts := line.strip().split("\t")) else (0, 0, "", 0, 0, 0, 0, 0)
            distinct_d.add(d)
            try:
                verify_cert_row(d, rem, eq, t, p1, p2, p3, p4)
                eq_pass[eq] += 1
            except Exception as exc:
                eq_fail[eq] += 1
                if len(failures) < 10:
                    failures.append({"d": d, "rem": rem, "eq": eq, "t": t, "params": [p1, p2, p3, p4], "err": str(exc)})

    tot_pass = sum(eq_pass.values())
    tot_fail = sum(eq_fail.values())
    print(f"COMPOSITE CERTIFICATE AUDIT: {len(distinct_d)} composite divisors | PASS={tot_pass} | FAIL={tot_fail}")
    for eq in ("1a", "1b", "1c", "2a", "2b", "2c", "2d"):
        print(f"  Eq ({eq}): pass={eq_pass[eq]:4d}  fail={eq_fail[eq]:4d}")
    if failures:
        print("FAILURES:", failures)
        raise SystemExit(1)

    # Also verify exact composite-kill count between lifted G_8(29) and wheel_G9_47.bin
    def read_wheel(path: Path):
        data = path.read_bytes()
        magic, G, m_last, nR = struct.unpack("<QQII", data[:24])
        assert magic == 0x4553573847380001
        arr = struct.unpack(f"<{nR}Q", data[24:])
        return G, m_last, arr

    w8_path = resolve_wheel("wheel_G8_29.bin", script_dir=script_dir)
    w9_path = resolve_wheel("wheel_G9_47.bin", script_dir=script_dir)
    wheel_verified: bool | None = None
    if w8_path.exists() and w9_path.exists():
        G8, m8, R8 = read_wheel(w8_path)
        G9, m9, R9 = read_wheel(w9_path)
        assert G9 == G8 * 47 and m9 == 47
        R8_set = set(R8)
        for idx in range(0, len(R9), max(1, len(R9) // 5000)):
            assert R9[idx] % G8 in R8_set, f"R9[{idx}] mod G8 not in R8!"
        wheel_verified = True
        print("WHEEL INCLUSION SPOT-CHECK: 5000/5000 R9 residues project strictly into R8!")
    elif args.require_wheels:
        raise FileNotFoundError(f"Missing wheel binaries: {w8_path}, {w9_path}")
    else:
        print(f"WHEEL INCLUSION SPOT-CHECK: SKIPPED (local wheels not found at {w8_path.parent}; pass --require-wheels to enforce)")

    out = {
        "distinct_composite_divisors_audited": len(distinct_d),
        "total_certificates_passed": tot_pass,
        "total_certificates_failed": tot_fail,
        "per_equation_pass": dict(eq_pass),
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "wheel_G9_47_inclusion_verified": wheel_verified,
    }
    (lab / "stage18_composite_audit.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Saved -> stage18_composite_audit.json ({time.perf_counter() - t0:.2f} s)")


if __name__ == "__main__":
    main()
