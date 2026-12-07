#!/usr/bin/env python3
"""
Independent Verifier A (Sorted Pairwise-XOR Path) for OEIS A394031 witnesses.

Zero shared code with verify_code_parity.py. Checks:
  1. SHA-256 integrity of every witness file against witnesses/SHA256SUMS.
  2. Exact small-n calibration against OEIS A394031: a(1..5) = 2, 3, 4, 6, 7,
     plus negative control (rejecting a 4-element zero-sum quad).
  3. Sorted-difference uniqueness of all |M|*(|M|-1)/2 unordered pairwise XORs
     for every witness in witnesses/*.txt (strictly increasing, min diff > 0).
  4. Independent polynomial-arithmetic check of the n = 37 (k = 9, |M| = 263,167)
     Theorem 1 certificate (irreducibility, Frobenius x^(2^18)=x, relTrace(gamma)=1,
     subfield K basis fixing & GF(2)-rank 9).
"""

from __future__ import annotations

import array
import hashlib
import pathlib
import sys
import time

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
WITNESS_DIR = REPO_ROOT / "witnesses"

EXPECTED_WITNESSES: list[tuple[str, int, int, str]] = [
    ("a394031_n13_m82_tie.txt", 13, 82, "tie"),
    ("a394031_n17_m288_x3.txt", 17, 288, "record (+9 over 279)"),
    ("a394031_n17_m288_x9.txt", 17, 288, "record (+9 over 279, alt x^9)"),
    ("a394031_n19_m554_x5.txt", 19, 554, "exceeds 552 (+2, alt x^5)"),
    ("a394031_n19_m555_x3.txt", 19, 555, "record (+3 over Dobbertin 552)"),
    ("a394031_n21_m1087_thm.txt", 21, 1087, "record (+18 over 1069, Thm 1 k=5)"),
    ("a394031_n23_m2121_x3.txt", 23, 2121, "record (+9 over 2112)"),
]


def is_sidon_sorted_xor(points: list[int], n: int) -> tuple[bool, str]:
    """Verify M is a binary Sidon set in GF(2)^n via sorted pairwise XORs."""
    limit = 1 << n
    m = len(points)
    if m == 0:
        return True, "empty"
    if any(not (0 <= x < limit) for x in points):
        return False, "element out of [0, 2^n)"
    pts = sorted(points)
    for idx in range(1, m):
        if pts[idx] == pts[idx - 1]:
            return False, f"duplicate element {pts[idx]}"
    diffs = array.array("I")
    for i in range(m):
        xi = pts[i]
        for j in range(i + 1, m):
            diffs.append(xi ^ pts[j])
    expected_pairs = m * (m - 1) // 2
    if len(diffs) != expected_pairs:
        return False, f"pair count mismatch {len(diffs)} != {expected_pairs}"
    sdiffs = sorted(diffs)
    if sdiffs and sdiffs[0] == 0:
        return False, "zero pairwise XOR found"
    for idx in range(1, len(sdiffs)):
        if sdiffs[idx] == sdiffs[idx - 1]:
            return False, f"duplicate pairwise XOR {sdiffs[idx]}"
    return True, f"{expected_pairs:,} distinct nonzero XORs"


def exact_max_sidon_small(n: int) -> int:
    """Exact exhaustive maximum Sidon set size in GF(2)^n for small n (<= 5)."""
    # By translation invariance, WLOG 0 in M; for n >= 1, by GL(n,2) WLOG 1 in M;
    # for n >= 2, WLOG 2 in M (since any 3-element set contains 2 lin. indep. nonzero vectors).
    if n == 1:
        return 2
    limit = 1 << n
    init = [0, 1, 2]
    used_diff = [False] * limit
    used_diff[1] = used_diff[2] = used_diff[3] = True
    best = len(init)
    chosen = list(init)

    def dfs(start: int) -> None:
        nonlocal best
        if len(chosen) > best:
            best = len(chosen)
        # Upper bound: each new point adds >= len(chosen) fresh nonzero diffs.
        rem_diffs = limit - 1 - len(chosen) * (len(chosen) - 1) // 2
        if len(chosen) == best and rem_diffs < len(chosen):
            return
        for cand in range(start, limit):
            ok = True
            added = []
            for x in chosen:
                d = x ^ cand
                if used_diff[d]:
                    ok = False
                    break
                used_diff[d] = True
                added.append(d)
            if ok:
                chosen.append(cand)
                dfs(cand + 1)
                chosen.pop()
            for d in added:
                used_diff[d] = False

    dfs(3)
    return best


def verify_sha256sums() -> None:
    sums_path = WITNESS_DIR / "SHA256SUMS"
    if not sums_path.exists():
        raise AssertionError(f"Missing {sums_path}")
    recorded: dict[str, str] = {}
    for raw in sums_path.read_text(encoding="utf-8").splitlines():
        line = raw.strip()
        if not line:
            continue
        digest, fname = line.split(None, 1)
        recorded[fname.strip()] = digest.lower()
    for fname, _, _, _ in EXPECTED_WITNESSES:
        assert fname in recorded, f"{fname} missing from SHA256SUMS"
        actual = hashlib.sha256((WITNESS_DIR / fname).read_bytes()).hexdigest()
        assert actual == recorded[fname], f"SHA-256 mismatch on {fname}: {actual} != {recorded[fname]}"
    print(f"[PASS] SHA256SUMS verified for {len(EXPECTED_WITNESSES)} witness files.")


def gf2_poly_mod(a: int, p: int) -> int:
    dp = p.bit_length() - 1
    while a.bit_length() - 1 >= dp:
        a ^= p << (a.bit_length() - 1 - dp)
    return a


def gf2_poly_mul(a: int, b: int) -> int:
    res = 0
    while b:
        if b & 1:
            res ^= a
        a <<= 1
        b >>= 1
    return res


def gf2_frob(x: int, steps: int, p: int) -> int:
    for _ in range(steps):
        x = gf2_poly_mod(gf2_poly_mul(x, x), p)
    return x


def verify_n37_certificate() -> None:
    k = 9
    m = 2 * k
    poly = 0x40081  # x^18 + x^7 + 1 = 262273
    gamma = 2852
    basis = [82242, 217100, 136311, 225336, 210654, 75633, 259112, 246722, 20793]

    assert poly == 262273 and poly.bit_length() - 1 == m
    # Trial division irreducibility up to degree m // 2 = 9
    for g in range(2, 1 << (m // 2 + 1)):
        assert gf2_poly_mod(poly, g) != 0, f"poly divisible by {g:#x}"
    assert gf2_frob(2, m, poly) == 2, "x^(2^18) != x"
    assert (gamma ^ gf2_frob(gamma, k, poly)) == 1, "relTrace(gamma) != 1"
    for b in basis:
        assert 0 < b < (1 << m)
        assert gf2_frob(b, k, poly) == b, f"basis elem {b} not fixed by Frob^9"
    # Check GF(2) linear independence of basis (9 vectors)
    pivots: dict[int, int] = {}
    for b in basis:
        v = b
        while v:
            msb = v.bit_length() - 1
            if msb in pivots:
                v ^= pivots[msb]
            else:
                pivots[msb] = v
                break
        assert v != 0, "basis is linearly dependent"
    assert len(pivots) == k
    size = (1 << (2 * k)) + (1 << (k + 1)) - 1
    assert size == 263167
    print(f"[PASS] n = 37 (k = 9) Theorem 1 certificate: poly=0x{poly:x} irreducible, "
          f"dim(K)={k}, |M|={size:,} (+298 over 262,869).")


def load_witness(path: pathlib.Path) -> list[int]:
    vals: list[int] = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        s = raw.strip()
        if not s or s.startswith("#"):
            continue
        vals.append(int(s, 0))
    return vals


def main() -> int:
    t0 = time.perf_counter()
    verify_sha256sums()

    # Calibration against OEIS A394031 exact terms a(1..5) = 2, 3, 4, 6, 7
    expected_small = {1: 2, 2: 3, 3: 4, 4: 6, 5: 7}
    got = {n: exact_max_sidon_small(n) for n in expected_small}
    assert got == expected_small, f"Calibration failed: {got} != {expected_small}"
    ok_neg, msg_neg = is_sidon_sorted_xor([0, 1, 2, 3], 4)
    assert not ok_neg, "Negative control failed to reject {0,1,2,3}!"
    print(f"[PASS] OEIS A394031 calibration a(1..5) = {[got[n] for n in range(1, 6)]}; "
          f"negative control rejected ({msg_neg}).")

    # Verify all 7 witness files
    for fname, n, expected_m, label in EXPECTED_WITNESSES:
        t1 = time.perf_counter()
        pts = load_witness(WITNESS_DIR / fname)
        assert len(pts) == expected_m, f"{fname}: expected |M|={expected_m}, got {len(pts)}"
        ok, detail = is_sidon_sorted_xor(pts, n)
        assert ok, f"{fname} FAILED: {detail}"
        dt = time.perf_counter() - t1
        print(f"[PASS] {fname:<28} n={n:2d}  |M|={len(pts):4d}  ({detail})  [{label}]  {dt:.2f}s")

    verify_n37_certificate()
    print(f"\nALL PATH-A (SORTED PAIRWISE-XOR) CHECKS PASSED in {time.perf_counter() - t0:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
