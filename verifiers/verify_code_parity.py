#!/usr/bin/env python3
"""
Independent Verifier B (Linear-Code Parity-Check Matrix Path) for OEIS A394031.

Zero shared code with verify_sidon_xor.py. Interprets each witness M (containing
0) as the parity-check matrix H whose N = |M| - 1 columns are M \\ {0}, defining
the binary linear code C = {c in GF(2)^N : H * c^T = 0}:
  1. Checks 0 in M, exact column count N = |M| - 1, and bounds 0 < col < 2^n.
  2. Uses a bit-packed syndrome bytearray to verify NO 1, 2, 3, or 4 pairwise
     distinct columns XOR to zero (proving d(C) >= 5).
  3. Performs GF(2) Gaussian elimination to prove exact rank(H) = n, hence
     code dimension K = N - n.
  4. Finds and independently checks an explicit weight-5 codeword witnessing
     d(C) <= 5, proving exact minimum distance d(C) = 5: [N, N - n, 5]_2.
  5. Cross-checks that the Lean CertData.lean certificates reconstruct the exact
     point sets stored in the four canonical record witness files (n=17,19,21,23).
  6. Runs a mutation negative control ensuring single-vector corruption fails.
"""

from __future__ import annotations

import pathlib
import re
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
WDIR = ROOT / "witnesses"
CERT_LEAN = ROOT / "SidonA394031" / "CertData.lean"

SPECS = [
    ("a394031_n13_m82_tie.txt", 13, 81),
    ("a394031_n17_m288_x3.txt", 17, 287),
    ("a394031_n17_m288_x9.txt", 17, 287),
    ("a394031_n19_m554_x5.txt", 19, 553),
    ("a394031_n19_m555_x3.txt", 19, 554),
    ("a394031_n21_m1087_thm.txt", 21, 1086),
    ("a394031_n23_m2121_x3.txt", 23, 2120),
]


def read_vectors(fp: pathlib.Path) -> list[int]:
    out = []
    with fp.open("r", encoding="utf-8") as fh:
        for line in fh:
            tok = line.split("#", 1)[0].strip()
            if tok:
                out.append(int(tok))
    return out


def check_parity_matrix_d_ge_5(cols: list[int], n: int) -> tuple[bool, str]:
    """Verify no 1, 2, 3, or 4 distinct columns sum to 0 using a syndrome bitset."""
    bound = 1 << n
    # Weight 1: no zero column; Weight 2: all columns distinct.
    col_bits = bytearray((bound + 7) >> 3)
    for c in cols:
        if c <= 0 or c >= bound:
            return False, f"invalid column {c}"
        byte_i, bit_m = c >> 3, 1 << (c & 7)
        if col_bits[byte_i] & bit_m:
            return False, f"weight-2 zero sum (duplicate col {c})"
        col_bits[byte_i] |= bit_m

    # Weight 3: no h_i ^ h_j equals some h_k (for distinct i,j,k; note i!=j => h_i^h_j != h_i, h_j since h_j,h_i != 0).
    # Weight 4: no two distinct unordered pairs {i,j}, {k,l} share the same XOR.
    pair_bits = bytearray((bound + 7) >> 3)
    num = len(cols)
    for i in range(num):
        ci = cols[i]
        for j in range(i + 1, num):
            s = ci ^ cols[j]
            bi, bm = s >> 3, 1 << (s & 7)
            if col_bits[bi] & bm:
                return False, f"weight-3 zero sum at syndrome {s}"
            if pair_bits[bi] & bm:
                return False, f"weight-4 zero sum at syndrome {s}"
            pair_bits[bi] |= bm
    return True, "d >= 5 confirmed"


def gf2_rank(cols: list[int], n: int) -> int:
    """Compute exact GF(2) column rank via row-oriented Gaussian elimination."""
    basis = [0] * n
    rk = 0
    for vec in cols:
        x = vec
        for r in range(n - 1, -1, -1):
            if (x >> r) & 1:
                if basis[r] == 0:
                    basis[r] = x
                    rk += 1
                    break
                x ^= basis[r]
        if rk == n:
            return n
    return rk


def find_weight5_codeword(cols: list[int]) -> tuple[int, int, int, int, int] | None:
    """Find five strictly increasing column indices whose XOR is 0."""
    # Map triple-or-pair sums from a small prefix for rapid collision lookup.
    pair_map: dict[int, tuple[int, int]] = {}
    lim = min(len(cols), 160)
    for i in range(lim):
        for j in range(i + 1, lim):
            s = cols[i] ^ cols[j]
            if s not in pair_map:
                pair_map[s] = (i, j)
    for a in range(lim):
        ca = cols[a]
        for b in range(a + 1, lim):
            cab = ca ^ cols[b]
            for c in range(b + 1, lim):
                need = cab ^ cols[c]
                hit = pair_map.get(need)
                if hit is not None:
                    i, j = hit
                    idxs = sorted({a, b, c, i, j})
                    if len(idxs) == 5:
                        i1, i2, i3, i4, i5 = idxs
                        assert (cols[i1] ^ cols[i2] ^ cols[i3] ^ cols[i4] ^ cols[i5]) == 0
                        return (i1, i2, i3, i4, i5)
    return None


def mul_mod(a: int, b: int, poly: int, m: int) -> int:
    top = 1 << m
    acc = 0
    while b:
        if b & 1:
            acc ^= a
        a <<= 1
        if a & top:
            a ^= poly
        b >>= 1
    return acc


def cube_mod(a: int, poly: int, m: int) -> int:
    return mul_mod(a, mul_mod(a, a, poly, m), poly, m)


def parse_lean_cert(src: str, name: str):
    pat = rf"@\[expose\] def {re.escape(name)}\s*:[^=]+:=\s*(.+?)(?=\n@\[expose\]|\n/--|\nend |\Z)"
    m = re.search(pat, src, flags=re.S)
    assert m is not None, f"Could not parse {name} from CertData.lean"
    body = m.group(1).strip()
    return eval(body, {"__builtins__": {}})


def verify_certdata_matches_witnesses() -> None:
    src = CERT_LEAN.read_text(encoding="utf-8")
    # Multi-fiber witnesses: n = 17, 19, 23
    for tag, m, fname in [
        ("17", 8, "a394031_n17_m288_x3.txt"),
        ("19", 9, "a394031_n19_m555_x3.txt"),
        ("23", 11, "a394031_n23_m2121_x3.txt"),
    ]:
        poly = parse_lean_cert(src, f"poly{tag}")
        fibers = parse_lean_cert(src, f"fibers{tag}")
        rebuilt = {(x << m) | cube_mod(x, poly, m) for x in range(1 << m)}
        for a, t, slist in fibers:
            for s in slist:
                rebuilt.add((1 << (2 * m)) | (a << m) | (t ^ s))
        disk = set(read_vectors(WDIR / fname))
        assert rebuilt == disk, f"CertData.lean mismatch for {fname}"

    # Subfield Theorem 1 witness: n = 21 (k = 5)
    k = 5
    m = 10
    poly = parse_lean_cert(src, "poly21")
    gamma = parse_lean_cert(src, "gamma21")
    kbasis = parse_lean_cert(src, "kBasis21")
    k_elems = []
    for mask in range(1 << k):
        val = 0
        for j in range(k):
            if (mask >> j) & 1:
                val ^= kbasis[j]
        k_elems.append(val)
    rebuilt21 = {(x << m) | cube_mod(x, poly, m) for x in range(1 << m)}
    for a in k_elems:
        gc = mul_mod(gamma, cube_mod(a, poly, m), poly, m)
        rebuilt21.add((1 << (2 * m)) | (a << m) | gc)
        if a != 0:
            rebuilt21.add((1 << (2 * m)) | (a << m) | (gc ^ a))
    disk21 = set(read_vectors(WDIR / "a394031_n21_m1087_thm.txt"))
    assert rebuilt21 == disk21, "CertData.lean mismatch for a394031_n21_m1087_thm.txt"
    print("[PASS] CertData.lean certificates reconstruct exact witnesses for n = 17, 19, 21, 23.")


def main() -> int:
    t0 = time.perf_counter()

    for fname, n, exp_cols in SPECS:
        t1 = time.perf_counter()
        vecs = read_vectors(WDIR / fname)
        assert 0 in vecs, f"{fname}: missing 0 vector"
        cols = [v for v in vecs if v != 0]
        assert len(cols) == exp_cols, f"{fname}: expected {exp_cols} nonzero cols, got {len(cols)}"
        ok, msg = check_parity_matrix_d_ge_5(cols, n)
        assert ok, f"{fname}: {msg}"
        rk = gf2_rank(cols, n)
        assert rk == n, f"{fname}: rank {rk} != {n}"
        w5 = find_weight5_codeword(cols)
        assert w5 is not None, f"{fname}: no weight-5 codeword found in prefix"
        dt = time.perf_counter() - t1
        print(f"[PASS] {fname:<28} code=[{exp_cols:4d}, {exp_cols - n:4d}, 5]_2  "
              f"rank={rk:2d}  w5={list(w5)}  {dt:.2f}s")

    # Negative mutation test: inject a weight-3 relation (c0 ^ c1) into n=13 witness
    mut = [v for v in read_vectors(WDIR / "a394031_n13_m82_tie.txt") if v != 0]
    mut[-1] = mut[0] ^ mut[1]
    ok_m3, msg_m3 = check_parity_matrix_d_ge_5(mut, 13)
    assert not ok_m3, "Mutation test (weight-3) failed!"
    mut[-1] = mut[0] ^ mut[1] ^ mut[2]
    ok_m4, msg_m4 = check_parity_matrix_d_ge_5(mut, 13)
    assert not ok_m4, "Mutation test (weight-4) failed!"
    print(f"[PASS] Mutation negative controls rejected ({msg_m3}; {msg_m4}).")

    verify_certdata_matches_witnesses()
    print(f"\nALL PATH-B (PARITY-CHECK CODE) CHECKS PASSED in {time.perf_counter() - t0:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
