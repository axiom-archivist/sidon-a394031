# New Binary Sidon Set Lower Bounds (`OEIS A394031`), Exact `[N, K, 5]₂` Linear Codes, and an Infinite Family in `GF(2)^(4k+1)`

Self-contained, **zero-Mathlib, zero-`sorry`, zero-`native_decide` Lean 4.35.0** formalization (with independent dual-path Python verifiers and external kernel checking) establishing **four new binary Sidon set lower bounds** for [OEIS A394031](https://oeis.org/A394031), **four corresponding exact minimum-distance-5 binary linear codes** `[N, N - n, 5]₂`, and a **universal algebraic infinite-family existence theorem** raising the second-order constant on 80% of dimensions `n ≡ 5 (mod 8)` from `√2` to `2`.

## Verified Results Summary

### 1. Lean 4.35.0 Kernel-Verified Theorems (`comparator.json`)

| Theorem (`SidonA394031.*`) | Dimension / Params | New Bound | Prior Published Best | Gain | Proof Witness / Method | Witness File |
| :--- | :---: | :---: | :---: | :---: | :--- | :--- |
| `sidon_lower_bound_17` | `GF(2)^17` | **`288`** | `279` (Thornburgh 2025) / `278` (CP 2026) | **`+9`** | Gold `x³`, 6 fibers (`poly = 0x11d`) | `witnesses/a394031_n17_m288_x3.txt` |
| `sidon_lower_bound_19` | `GF(2)^19` | **`555`** | `552` (Dobbertin; Kölsch Nov 2026) / `544` (classical) | **`+3`** | Gold `x³`, 6 fibers (`poly = 0x211`) | `witnesses/a394031_n19_m555_x3.txt` |
| `sidon_lower_bound_21` | `GF(2)^21` | **`1,087`** | `1,069` (Thornburgh 2025) / `1,068` (CP 2026) | **`+18`** | Two-slice construction, `k = 5` (`poly = 0x409`, `γ = 182`) | `witnesses/a394031_n21_m1087_thm.txt` |
| `sidon_lower_bound_23` | `GF(2)^23` | **`2,121`** | `2,112` (CP 2026 Table 2) | **`+9`** | Gold `x³`, 7 fibers (`poly = 0x805`) | `witnesses/a394031_n23_m2121_x3.txt` |
| `linear_code_287_270_5` | `[287, 270, 5]₂` | exact `d = 5` | — | — | Parity-check matrix `M \ {0}` (`n = 17`) | `witnesses/a394031_n17_m288_x3.txt` |
| `linear_code_554_535_5` | `[554, 535, 5]₂` | exact `d = 5` | — | — | Parity-check matrix `M \ {0}` (`n = 19`) | `witnesses/a394031_n19_m555_x3.txt` |
| `linear_code_1086_1065_5` | `[1086, 1065, 5]₂` | exact `d = 5` | — | — | Parity-check matrix `M \ {0}` (`n = 21`) | `witnesses/a394031_n21_m1087_thm.txt` |
| `linear_code_2120_2097_5` | `[2120, 2097, 5]₂` | exact `d = 5` | — | — | Parity-check matrix `M \ {0}` (`n = 23`) | `witnesses/a394031_n23_m2121_x3.txt` |
| `subfield_gold_infinite_family` | `GF(2)^(4k+1)`, odd `k ≥ 1` | **`2^(2k) + 2^(k+1) - 1`** | `~2^(2k) + √2 · 2^k` (for `k ≢ 2 mod 5`) | `≈ 0.5858 · 2^k` | Existential bound (`∃ f`, witnessed via two-slice set) | Algebraic proof (`Solution.lean`) |

### 2. Additional Python-Verified Witnesses & Certificates

| File / Certificate | `n` | Size `\|M\|` | Linear Code | Maximality (C++ scan) | Note |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `witnesses/a394031_n17_m288_x9.txt` | `17` | `288` | `[287, 270, 5]₂` | Maximal (`2¹⁷` scanned) | Gold `x⁹`, 6 fibers; **affine inequivalence vs `x³` NOT tested** |
| `witnesses/a394031_n19_m554_x5.txt` | `19` | `554` | `[553, 534, 5]₂` | Maximal (`2¹⁹` scanned) | Gold `x⁵`, `+2` over Dobbertin `552` |
| `witnesses/a394031_n13_m82_tie.txt` | `13` | `82` | `[81, 68, 5]₂` | — | Matches standing `n = 13` record `82` |
| `n = 37` (`k = 9`) cert (`verify_sidon_xor.py`) | `37` | `263,167` | — | — | Two-slice instance: `x¹⁸ + x⁷ + 1` (`0x40081`), `γ = 2852` (`+298` over `262,869`); checked in Python only (not `rfl`-checked in Lean to keep external checker runtimes low) |

*(Maximality of the canonical witnesses `n = 17` (`x³`), `n = 19` (`x³`), and `n = 21` (`k = 5`) was verified exhaustively in C++ over all `2^n` vectors; `n = 23` was not exhaustively scanned for maximality. Maximality is not formalized in Lean.)*

---

## Theorem 1: Infinite-Family Existence Result and Two-Slice Construction

### Formal Theorem Statement (`SidonA394031.subfield_gold_infinite_family`)

*Let $k \ge 1$ be odd, let $L$ be a characteristic-$2$ field satisfying $z^{2^{2k}} = z$ for all $z \in L$ equipped with an injective enumeration of $2^{2k}$ elements, and let its Frobenius-fixed subfield $K = \{x \in L : x^{2^k} = x\}$ have cardinality $2^k$ (given by a bijection from $\mathrm{Fin}(2^k)$ sending $0 \mapsto 0$). Then the elementary abelian $2$-group $L \times L \times \mathbb{F}_2$ (isomorphic to $\mathbb{F}_2^{4k+1}$) contains a binary Sidon set of cardinality*

$$|M| = 2^{2k} + 2^{k+1} - 1.$$

*(Exact Lean conclusion: `Challenge.lean` states the existential result `∃ f : Fin (2 ^ (2 * k) + 2 ^ (k + 1) - 1) → α × α × Bool, ValidFieldSidon F (2 ^ (2 * k) + 2 ^ (k + 1) - 1) f`. It does not identify the witness points or quantify over a parameter $\gamma$ in the compared statement; the explicit set below is the informal construction account and the internal proof witness built inside `Solution.lean`.)*

### Informal Construction & 6-Line Proof Account (Witness Built in `Solution.lean`)

To prove `subfield_gold_infinite_family`, let $\mathrm{Tr}_{L/K}(z) = z + z^{2^k}$. Because $|L| = 2^{2k} > 2^k = |K|$, there exists $\beta \in L \setminus K$, and setting $\gamma = \beta / (\beta + \beta^{2^k})$ produces an element $\gamma \in L$ with $\mathrm{Tr}_{L/K}(\gamma) = 1$ (informally, any $\gamma \in L$ with $\mathrm{Tr}_{L/K}(\gamma) = 1$ works in the same argument). Define the two-slice set $M = (A \times \{0\}) \cup (B \times \{1\}) \subseteq L \times L \times \mathbb{F}_2$ by

$$A = \{(x, x^3) : x \in L\}, \qquad B = \{(a, \gamma a^3) : a \in K\} \cup \{(a, \gamma a^3 + a) : a \in K \setminus \{0\}\}.$$

Then $|M| = |A| + |B| = 2^{2k} + (2^k + 2^k - 1) = 2^{2k} + 2^{k+1} - 1$, and $M$ is a binary Sidon set.

**Proof.** Any four-element zero sum in $M$ uses either `(4, 0)`, `(2, 2)`, or `(0, 4)` elements from slices `0` and `1`:

1. **`(4, 0)` (all in $A$):** $x \mapsto x^3$ is APN on every field of characteristic $2$, since for $u = x + y \neq 0$, $(x^3 + y^3) + (x'^3 + y'^3) = (x + x')(x + x' + u)u = 0$ forces $\{x, y\} = \{x', y'\}$.
2. **`(2, 2)` (disjoint difference sets $D(A) \cap D(B) = \emptyset$):** For distinct $x, y \in L$ with $u = x + y \neq 0$, setting $z = x/u$ gives $(x^3 + y^3)/u^3 = z^2 + z + 1$. Since $2k$ is even, $\mathrm{Tr}_L(1) = 0$ and $\mathrm{Tr}_L(z^2 + z) = 0$, so every nonzero difference $(u, v) \in D(A)$ satisfies $\mathrm{Tr}_L(v / u^3) = 0$. Conversely, for distinct $(a, y_a), (b, y_b) \in B$ with $u = a + b \in K \setminus \{0\}$, we have $y_a + y_b = \gamma(a^3 + b^3) + s$ for some $s \in \{0, a, b, a+b\} \subseteq K$. Since $\mathrm{Tr}_{L/K}$ is $K$-linear, vanishes on $K$, and satisfies $\mathrm{Tr}_{L/K}(\gamma) = 1$,
   $$\mathrm{Tr}_L\!\left(\frac{y_a + y_b}{u^3}\right) = \mathrm{Tr}_K\!\left(\mathrm{Tr}_{L/K}\!\left(\frac{\gamma(a^3 + b^3) + s}{u^3}\right)\right) = \mathrm{Tr}_K\!\left(\frac{a^3 + b^3}{u^3}\right) = \mathrm{Tr}_K(w^2 + w + 1) = \mathrm{Tr}_K(1) = 1,$$
   where $w = a/u \in K$ and $\mathrm{Tr}_K(1) = 1$ because $k$ is odd. Contradiction.
3. **`(0, 4)` ($B$ is Sidon):** For every $(a, y) \in B$, $\mathrm{Tr}_{L/K}(y) = a^3$. Suppose $(a_1, y_1) + (a_2, y_2) = (a_3, y_3) + (a_4, y_4)$ for four distinct points of $B$.
   - If $a_1 = a_2$, then $a_3 = a_4$; distinctness forces $y_1 + y_2 = a_1$ and $y_3 + y_4 = a_3$, so $a_1 = a_3$, forcing two points in the 2-element fiber over $a_1$ to coincide.
   - If $a_1 \neq a_2$, applying $\mathrm{Tr}_{L/K}$ to $y_1 + y_2 = y_3 + y_4$ gives $a_1^3 + a_2^3 = a_3^3 + a_4^3$. Because $a \mapsto a^3$ is APN on $K$, $\{a_1, a_2\} = \{a_3, a_4\}$. WLOG $a_1 = a_3$ and $a_2 = a_4$; distinctness forces $y_1 + y_3 = a_1$ and $y_2 + y_4 = a_2$, contradicting $a_1 \neq a_2$. $\square$

### Comparison Across Odd `k` (`n = 4k + 1`)

| `k` | `n = 4k + 1` | `n mod 40` | Theorem 1: `2^(2k) + 2^(k+1) - 1` | Prior Best / Dobbertin | Status |
| :---: | :---: | :---: | :---: | :---: | :--- |
| `1` | `5` | `5` | `7` | `7` (exact, OEIS A394031) | Optimal |
| `3` | `13` | `13` | `79` | `82` (CP 2026) | Below `82` |
| `5` | `21` | `21` | **`1,087`** | `1,069` (Thornburgh 2025) | **`+18` (Lean-proved)** |
| `7` | `29` | `29` | `16,639` | **`16,672`** (Dobbertin; Kölsch 2026) | **Dobbertin wins (`k ≡ 2 mod 5`)** |
| `9` | `37` | `37` | **`263,167`** | `262,869` (Thornburgh 2025) | **`+298` (Python cert + Lean Thm 1)** |
| `11` | `45` | `5` | **`4,198,399`** | `~4,197,200` (`√2 · 2¹¹` term) | Beats prior (`k ≢ 2 mod 5`) |
| `13` | `53` | `13` | **`67,125,247`** | `~67,120,400` (`√2 · 2¹³` term) | Beats prior (`k ≢ 2 mod 5`) |

> **Important caveat (`k ≡ 2 mod 5`):** When `k` is odd and `k ≡ 2 (mod 5)` (i.e., `n = 4k + 1 ≡ 29 (mod 40)`, writing `n = 10r - 1` with `r = (2k + 1)/5`), Dobbertin APN hyperplane intersections yield `2^(5r-1) + 2^(3r-1) + 2^(2r-1)` (unconditional via Kölsch, Nov 2026), which exceeds `2^(2k) + 2^(k+1) - 1` (e.g., `16,672 > 16,639` at `n = 29`). Theorem 1 beats all published bounds on all odd `k ≥ 5` with `k ≢ 2 (mod 5)` — i.e., **80% of all dimensions `n ≡ 5 (mod 8)`**.

---

## Multi-Fiber Architecture & Witness Encoding

All on-disk files in `witnesses/*.txt` list decimal integers `v ∈ [0, 2^n)` with canonical bit layout

$$v = (\text{flag} \ll 2m) \mid (x \ll m) \mid y, \qquad n = 2m + 1,$$

representing `(x, y, flag) ∈ GF(2^m) × GF(2^m) × {0, 1}` (always containing `0`). For `n = 17, 19, 23`, the second slice `B` is packed as a union of `r` vertical fibers `{(a_i, t_i ⊕ s) : s ∈ S_i}` satisfying:

1. `{a_0, …, a_{r-1}}` is a Sidon set in `GF(2^m)` (`checkNoQuad`).
2. For every pair `i < j`, with certified inverse `c_{ij} = (a_i ⊕ a_j)^{-3}`:
   - `Tr_m((t_i ⊕ t_j) · c_{ij}) = 1` if `m` is even, `0` if `m` is odd (opposite to `D(G_{x³})`),
   - `Tr_m(s · c_{ij}) = 0` for every `s ∈ S_i ∪ S_j`.
3. All unordered intra-fiber differences `s ⊕ s'` (`s ≠ s' ∈ S_i`, across all `i`) are **globally pairwise distinct** and nonzero.

This reduces the kernel verification complexity of a 2,121-point set (`2,248,260` pairwise XORs) to a compact **4 KB** certificate in `SidonA394031/CertData.lean` (`r = 7` fibers of sizes `[9, 11, 12, 9, 8, 9, 15]`, `21` precomputed inverses, and `362` intra-fiber differences), verified using:
- Little-endian `List Bool` polynomial ring arithmetic `GF(2)[X]` (`SidonA394031/PolyGF2.lean`),
- Tree-recursive trial-division irreducibility (`allMonicDeg`, recursion depth `≤ m / 2`),
- Single-pass linear squaring (`psq`, avoiding call-by-name `let`-duplication in `whnf`),
- Precomputed `GF(2)`-linear trace bases `Tr_m(X^j)` (`tb17 = [0,0,0,0,0,1,0,0]`, `tb19 = [1,0,0,0,0,1,0,0,0]`, `tb23 = [1,0,0,0,0,0,0,0,0,1,0]`),
- Pure kernel reflection `rfl` (**no `native_decide`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`**).

---

## Repository Structure

```text
sidon-a394031/
├── Challenge.lean                 # Statement-only surface (9 theorems, module/public section)
├── Solution.lean                  # Complete zero-Mathlib, zero-sorry, zero-native_decide proofs
├── SidonA394031.lean              # Library root re-exporting PolyGF2 and CertData
├── SidonA394031/
│   ├── PolyGF2.lean               # GF(2)[X] ring, pdivmod, pgcdExt, allMonicDeg irreducibility
│   └── CertData.lean              # Compact multi-fiber, subfield, rank, and weight-5 certificates
├── comparator.json                # Palomar Registry Comparator config (9 theorems, nanoda enabled)
├── formalization.yaml             # Palomar Registry metadata (schema v0.4)
├── lakefile.toml                  # Zero external package dependencies
├── lake-manifest.json             # Empty manifest ("packages": [])
├── lean-toolchain                 # leanprover/lean4:v4.35.0
├── verifiers/
│   ├── verify_sidon_xor.py        # Path A: SHA-256, OEIS a(1..5) calibration, sorted XOR, n=37 cert
│   └── verify_code_parity.py      # Path B: bit-packed syndrome table, GF(2) rank, d=5, CertData match
├── witnesses/
│   ├── SHA256SUMS                 # SHA-256 digests of all 7 witness files
│   ├── a394031_n13_m82_tie.txt
│   ├── a394031_n17_m288_x3.txt
│   ├── a394031_n17_m288_x9.txt
│   ├── a394031_n19_m554_x5.txt
│   ├── a394031_n19_m555_x3.txt
│   ├── a394031_n21_m1087_thm.txt
│   └── a394031_n23_m2121_x3.txt
├── search/                        # C++17 OpenMP search programs used to discover witnesses
│   ├── gold_fiber_sweep.cpp
│   ├── hybrid_strike.cpp
│   ├── smash_r678.cpp
│   └── smash_records.cpp
└── LICENSE                        # MIT License (Copyright (c) 2026 Yassir Essai)
```

---

## Reproduction & Verification

### Lean 4.35.0 Build & External Checkers

```bash
# 1. Build Challenge, SidonA394031, and Solution (zero Mathlib downloads)
lake build

# 2. Verify permitted axioms (subset of [propext, Classical.choice, Quot.sound])
lake env lean --stdin <<'EOF'
import Solution
#print axioms SidonA394031.sidon_lower_bound_17
#print axioms SidonA394031.sidon_lower_bound_19
#print axioms SidonA394031.sidon_lower_bound_21
#print axioms SidonA394031.sidon_lower_bound_23
#print axioms SidonA394031.linear_code_287_270_5
#print axioms SidonA394031.linear_code_554_535_5
#print axioms SidonA394031.linear_code_1086_1065_5
#print axioms SidonA394031.linear_code_2120_2097_5
#print axioms SidonA394031.subfield_gold_infinite_family
EOF

# 3. Independent Python verifiers (Python 3.10+, standard library only)
python3 verifiers/verify_sidon_xor.py
python3 verifiers/verify_code_parity.py
(cd witnesses && sha256sum -c SHA256SUMS)
```

### Observed Local Verification Matrix (2-vCPU x86\_64 VM, Lean `v4.35.0`)

| Checker / Verifier | Result | Wall Time | Details |
| :--- | :---: | :---: | :--- |
| Lean 4.35.0 kernel (`lake build`) | **PASS** | `2m48.45s` | `Solution` `168s`; zero errors, zero warnings outside `Challenge.lean`'s 9 `sorry` stubs |
| `#print axioms` (all 9 theorems) | **PASS** | `< 11s` | Strictly `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, `ofReduceBool`, `trustCompiler`) |
| `Challenge` vs `Solution` kernel `Expr` | **PASS** | `< 30s` | Exact match on all 11 defs/constructors (`levelParams`, `type`, `value?`) and all 9 theorem types |
| `nanoda_bin 0.4.19` (via `lean4export 3.1.0`) | **PASS** | `55.83s` | `2,923` decls, `0` typechecker errors, `unpermitted_axiom_hard_error: true` (`4.83s` export, `21M`) |
| `con-leche --verified` | **PASS** | `1m17.85s` | `2,710` declaration records accepted (formally verified checker) |
| `leanchecker` | **PASS** | `1m15.14s` | Exit code `0` on `Solution` |
| `leanchecker-paranoid` | **PASS** | `1m51.53s` | Exit code `0` on `Solution` |
| `verifiers/verify_sidon_xor.py` | **PASS** | `1.99s` | `SHA256SUMS`, OEIS `a(1..5)` exact calibration, sorted XOR (7 witnesses), `n = 37` (`k = 9`) cert |
| `verifiers/verify_code_parity.py` | **PASS** | `1.39s` | Syndrome table (`d ≥ 5`), GF(2) rank, explicit `w = 5`, negative controls, `CertData.lean` match |

*(Note: the local toolchain's bundled `lean4lean` binary exited with `incompatible header` reading `Solution.olean` and is not counted above. `nanoda_bin 0.4.19` printed one non-fatal pretty-printer notice, `"Unable to print axioms"`, while exiting `0` with zero typechecker errors and strict axiom enforcement.)*

### Witness SHA-256 Digests

```text
a42ea5d4ff021b03407f21189a6919614f64cda8822a77d4d992c6aec13da821  a394031_n13_m82_tie.txt
08bed1d053ebce993d54f53cf6fddf14399b03ee8a55957b6724bd44824eca04  a394031_n17_m288_x3.txt
6d7218a44a3e4625cbeb93ef06beb692a9033cd3322b190bb6b931ffa7cf0ff4  a394031_n17_m288_x9.txt
7cc8912bb8665a0fa158911ab6dc1ad8d2bebcde11adeed2edb8c3d051a54329  a394031_n19_m554_x5.txt
6b43750f51edaed89315b5d15a02c85109a4384a42a940f01ffb61ad80364b6b  a394031_n19_m555_x3.txt
8420a3b5c9ac755489820b3dffb22e3a05e3347b4f828a77545ce372976ee0f6  a394031_n21_m1087_thm.txt
d0d379549204c474c2bc7c0bbc5deb05b5a956897b7c95d24941929a5a70b46e  a394031_n23_m2121_x3.txt
```

---

## Scope Caveats & Transparency

* **Lower bounds only:** None of the concrete theorems establish matching upper bounds `s_max(GF(2)^n) = m`.
* **Existential formal statement for `subfield_gold_infinite_family`:** In `Challenge.lean`, `subfield_gold_infinite_family` formally asserts the existence of a binary Sidon set of cardinality `2^(2k) + 2^(k+1) - 1` in `L × L × GF(2)` without naming its points or quantifying over a parameter `γ`. The displayed two-slice set `(A × {0}) ∪ (B × {1})` with `Tr_{L/K}(γ) = 1` is the informal construction account (implemented inside `Solution.lean` to prove the existential goal).
* **Finite field input to `subfield_gold_infinite_family`:** Because this repository is zero-Mathlib, `subfield_gold_infinite_family` takes the characteristic-2 field `L` (satisfying `∀ z, z^(2^(2k)) = z` with an injective `2^(2k)`-element enumeration) and its Frobenius-fixed subfield `K` (size `2^k`) as explicit inputs. All four concrete Sidon bounds (`n = 17, 19, 21, 23`) and all four linear code theorems are **100% unconditional**, building `GF(2^m) = GF(2)[X]/(p)` from scratch with certified irreducibility.
* **Inequivalence untested:** We do not claim that `a394031_n17_m288_x3.txt` and `a394031_n17_m288_x9.txt` are affinely inequivalent.
* **Literature audit caveats (December 2026):** Interactive query tables at `mint.sbg.ac.at` were not directly reachable beyond static descriptions; priority outside the indexed public sources listed below is left open.
* **AI disclosure:** Proof discovery, C++17 search programs, independent Python verifiers, zero-Mathlib Lean 4 formalization, and documentation were produced by Yassir Essai in collaboration with **Gemini 4 (Antigravity)**.

## References

1. A. Udovenko, *OEIS A394031: Maximum size of a Sidon set in $\mathbb{F}_2^n$*, March 2026 (last modified October 29, 2026), <https://oeis.org/A394031>.
2. I. Czerwinski and A. Pott, *On large Sidon sets*, *J. Combin. Theory Ser. A* **220** (2026), 106129, <https://arxiv.org/abs/2411.12911> (`v3`, January 1, 2026).
3. Thornburgh, *On generalizing cryptographic results to Sidon sets in $\mathbb{F}_2^n$*, January 2025, <https://arxiv.org/abs/2501.11184>.
4. Thornburgh, *A new upper bound for Sidon sets in $\mathbb{F}_2^{4k+3}$*, September 2026, <https://arxiv.org/abs/2609.27731>.
5. L. Kölsch, *The Walsh spectrum of the Dobbertin APN function*, November 2026, <https://arxiv.org/abs/2611.18907>.
