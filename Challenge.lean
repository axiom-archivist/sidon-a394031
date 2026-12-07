module

public section

/-!
# Large Binary Sidon Sets (OEIS A394031), Exact `[N, K, 5]_2` Linear Codes, and an Infinite Family in `GF(2)^(4k+1)`

Advertised statement surface for Palomar Registry Comparator verification.

A subset `M ⊆ GF(2)^n` is a **(binary) Sidon set** if the sum of four pairwise
distinct elements of `M` is never zero (equivalently, all `|M|(|M| - 1)/2`
unordered pairwise sums are distinct). `OEIS A394031` records the maximum size
`s_max(GF(2)^n)` of a binary Sidon set in `GF(2)^n` (exact values known for
`n ≤ 10`: `2, 3, 4, 6, 7, 9, 12, 18, 24, 34`).

Every binary Sidon set `M ⊆ GF(2)^n` containing `0` with full affine rank `n`
yields a parity-check matrix `H` (whose columns are `M \ {0}`) defining a binary
linear code `[|M| - 1, |M| - 1 - n, d]_2` with `d ≥ 5`.

This module advertises nine theorems:
1. Four unconditional concrete binary Sidon lower bounds in `GF(2)^n`:
   - `sidon_lower_bound_17`: `s_max(GF(2)^17) ≥ 288` (previous best: `279`, `+9`).
   - `sidon_lower_bound_19`: `s_max(GF(2)^19) ≥ 555` (previous best: `552` via Dobbertin APN, `+3`).
   - `sidon_lower_bound_21`: `s_max(GF(2)^21) ≥ 1087` (previous best: `1069`, `+18`; `k = 5` instance of Theorem 1).
   - `sidon_lower_bound_23`: `s_max(GF(2)^23) ≥ 2121` (previous best: `2112`, `+9`).
2. Four unconditional exact minimum-distance-5 binary linear code existence theorems:
   - `linear_code_287_270_5`: existence of a `[287, 270, 5]_2` linear code.
   - `linear_code_554_535_5`: existence of a `[554, 535, 5]_2` linear code.
   - `linear_code_1086_1065_5`: existence of a `[1086, 1065, 5]_2` linear code.
   - `linear_code_2120_2097_5`: existence of a `[2120, 2097, 5]_2` linear code.
3. One universal algebraic infinite-family theorem:
   - `subfield_gold_infinite_family`: for every odd `k ≥ 1` and every characteristic-2
     field `L` of size `2^(2k)` satisfying `∀ z, z^(2^(2k)) = z` whose Frobenius-fixed
     subfield `K = {x ∈ L : x^(2^k) = x}` has size `2^k`, `L × L × GF(2)` contains a
     binary Sidon set of exact cardinality `2^(2k) + 2^(k+1) - 1`.

Scope caveats:
- The concrete bounds prove lower bounds `s_max(GF(2)^n) ≥ m`, not exact maxima.
- For odd `k ≡ 2 (mod 5)` (i.e., `n = 4k + 1 ≡ 29 (mod 40)`, such as `n = 29`),
  Dobbertin APN hyperplane intersections (`2^(5r-1) + 2^(3r-1) + 2^(2r-1)`,
  Kölsch 2026) exceed `2^(2k) + 2^(k+1) - 1`. On all odd `k ≥ 5` with
  `k ≢ 2 (mod 5)` (80% of dimensions `n ≡ 5 (mod 8)`), `2^(2k) + 2^(k+1) - 1`
  strictly exceeds the prior Czerwinski–Pott / Thornburgh lower bounds.
- `subfield_gold_infinite_family` takes the finite field `L` of order `2^(2k)`
  and its Frobenius-fixed subfield `K` of order `2^k` as explicit input
  (zero-Mathlib formalization; general existence of `GF(2^(2k))` for arbitrary
  `k` is not re-proved from scratch). All four concrete lower bounds (`n = 17,
  19, 21, 23`) and all four linear code theorems are 100% unconditional.
  An additional `k = 9` (`n = 37`, `|M| = 263,167`) irreducible polynomial and
  subfield basis certificate instantiating Theorem 1 is verified independently
  in `verifiers/verify_sidon_xor.py`.

All `sorry` occurrences in this file are intentional statement-only holes
matched against the completely `sorry`-free, zero-Mathlib `Solution.lean`.
-/

namespace SidonA394031

/-- Coordinatewise addition (XOR) in `GF(2)^n`. -/
@[expose] def vecAdd {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)

/-- The zero vector in `GF(2)^n`. -/
@[expose] def vecZero (n : Nat) : Fin n → Bool :=
  fun _ => false

/-- XOR-sum of a list of vectors in `GF(2)^n`. -/
@[expose] def vecSumList {n : Nat} : List (Fin n → Bool) → (Fin n → Bool)
  | [] => vecZero n
  | v :: vs => vecAdd v (vecSumList vs)

/-- The `r`-th standard basis vector in `GF(2)^n`. -/
@[expose] def stdBasis (n : Nat) (r : Fin n) : Fin n → Bool :=
  fun i => decide (i = r)

/-- `f : Fin m → (Fin n → Bool)` exhibits an `m`-element binary Sidon set in
`GF(2)^n`: its `m` vectors are pairwise distinct and no four pairwise distinct
vectors sum to zero. -/
@[expose] def ValidSidonSet (n m : Nat) (f : Fin m → (Fin n → Bool)) : Prop :=
  (∀ i j : Fin m, i ≠ j → f i ≠ f j) ∧
  (∀ i j k l : Fin m,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    vecAdd (vecAdd (f i) (f j)) (vecAdd (f k) (f l)) ≠ vecZero n)

/-- Parity-check matrix specification of an exact `[N, N - n, 5]_2` binary
linear code `C = {c ∈ GF(2)^N : ∑_{c_i = 1} H_i = 0}`:
no 1, 2, 3, or 4 pairwise distinct columns of `H` sum to zero (`d ≥ 5`),
the columns span all of `GF(2)^n` (`rank(H) = n`, so `dim(C) = N - n`),
and five pairwise distinct columns sum to zero (`d ≤ 5`, hence exact `d = 5`). -/
@[expose] def ValidLinearCode5 (n N : Nat) (H : Fin N → (Fin n → Bool)) : Prop :=
  (∀ i : Fin N, H i ≠ vecZero n) ∧
  (∀ i j : Fin N, i ≠ j → vecAdd (H i) (H j) ≠ vecZero n) ∧
  (∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
    vecAdd (vecAdd (H i) (H j)) (H k) ≠ vecZero n) ∧
  (∀ i j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    vecAdd (vecAdd (H i) (H j)) (vecAdd (H k) (H l)) ≠ vecZero n) ∧
  (∀ r : Fin n, ∃ cols : List (Fin N), vecSumList (cols.map H) = stdBasis n r) ∧
  (∃ i₁ i₂ i₃ i₄ i₅ : Fin N,
    i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₁ ≠ i₅ ∧
    i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₂ ≠ i₅ ∧
    i₃ ≠ i₄ ∧ i₃ ≠ i₅ ∧ i₄ ≠ i₅ ∧
    vecSumList [H i₁, H i₂, H i₃, H i₄, H i₅] = vecZero n)

/-- Elementary specification of a field of characteristic 2. -/
structure Char2Field (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  inv : α → α
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_zero : ∀ a, add a zero = a
  add_self : ∀ a, add a a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Iterated Frobenius endomorphism `x ↦ x^(2^k)` in a characteristic-2 field. -/
@[expose] def frob {α : Type} (F : Char2Field α) : Nat → α → α
  | 0, x => x
  | k + 1, x => let y := frob F k x; F.mul y y

/-- Group addition in `L × L × GF(2)`. -/
@[expose] def ptAdd {α : Type} (F : Char2Field α) (p q : α × α × Bool) : α × α × Bool :=
  (F.add p.1 q.1, F.add p.2.1 q.2.1, xor p.2.2 q.2.2)

/-- An `m`-element binary Sidon set in the elementary abelian 2-group `L × L × GF(2)`. -/
@[expose] def ValidFieldSidon {α : Type} (F : Char2Field α) (m : Nat)
    (f : Fin m → α × α × Bool) : Prop :=
  (∀ i j : Fin m, i ≠ j → f i ≠ f j) ∧
  (∀ i j k l : Fin m,
    i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    ptAdd F (ptAdd F (f i) (f j)) (ptAdd F (f k) (f l)) ≠ (F.zero, F.zero, false))

/-- OEIS A394031 lower bound `s_max(GF(2)^17) ≥ 288` (Gold `x^3`, 6 fibers; `+9` over `279`). -/
theorem sidon_lower_bound_17 :
    ∃ f : Fin 288 → (Fin 17 → Bool), ValidSidonSet 17 288 f := by
  sorry

/-- OEIS A394031 lower bound `s_max(GF(2)^19) ≥ 555` (Gold `x^3`, 6 fibers; `+3` over Dobbertin `552`). -/
theorem sidon_lower_bound_19 :
    ∃ f : Fin 555 → (Fin 19 → Bool), ValidSidonSet 19 555 f := by
  sorry

/-- OEIS A394031 lower bound `s_max(GF(2)^21) ≥ 1087` (Theorem 1 at `k = 5`; `+18` over `1069`). -/
theorem sidon_lower_bound_21 :
    ∃ f : Fin 1087 → (Fin 21 → Bool), ValidSidonSet 21 1087 f := by
  sorry

/-- OEIS A394031 lower bound `s_max(GF(2)^23) ≥ 2121` (Gold `x^3`, 7 fibers; `+9` over `2112`). -/
theorem sidon_lower_bound_23 :
    ∃ f : Fin 2121 → (Fin 23 → Bool), ValidSidonSet 23 2121 f := by
  sorry

/-- Existence of a binary linear `[287, 270, 5]_2` code (exact minimum distance `5`). -/
theorem linear_code_287_270_5 :
    ∃ H : Fin 287 → (Fin 17 → Bool), ValidLinearCode5 17 287 H := by
  sorry

/-- Existence of a binary linear `[554, 535, 5]_2` code (exact minimum distance `5`). -/
theorem linear_code_554_535_5 :
    ∃ H : Fin 554 → (Fin 19 → Bool), ValidLinearCode5 19 554 H := by
  sorry

/-- Existence of a binary linear `[1086, 1065, 5]_2` code (exact minimum distance `5`). -/
theorem linear_code_1086_1065_5 :
    ∃ H : Fin 1086 → (Fin 21 → Bool), ValidLinearCode5 21 1086 H := by
  sorry

/-- Existence of a binary linear `[2120, 2097, 5]_2` code (exact minimum distance `5`). -/
theorem linear_code_2120_2097_5 :
    ∃ H : Fin 2120 → (Fin 23 → Bool), ValidLinearCode5 23 2120 H := by
  sorry

/-- **Subfield Gold Multi-Fiber Infinite-Family Theorem.**
For every odd `k ≥ 1` and every characteristic-2 field `L` of order `2^(2k)`
satisfying `∀ z, z^(2^(2k)) = z` whose Frobenius-fixed subfield
`K = {x ∈ L : x^(2^k) = x}` has order `2^k`, the group `L × L × GF(2)`
(isomorphic to `GF(2)^(4k+1)`) contains a binary Sidon set of exact size
`2^(2k) + 2^(k+1) - 1`. -/
theorem subfield_gold_infinite_family {α : Type} (F : Char2Field α) (k : Nat)
    (hk : k % 2 = 1)
    (hF2k : ∀ z : α, frob F (2 * k) z = z)
    (eL : Fin (2 ^ (2 * k)) → α)
    (heL : ∀ i j, eL i = eL j → i = j)
    (eK : Fin (2 ^ k) → α)
    (heK_inj : ∀ i j, eK i = eK j → i = j)
    (heK_sub : ∀ i, frob F k (eK i) = eK i)
    (heK_surj : ∀ a : α, frob F k a = a → ∃ i : Fin (2 ^ k), eK i = a)
    (heK_zero : eK ⟨0, Nat.two_pow_pos k⟩ = F.zero) :
    ∃ f : Fin (2 ^ (2 * k) + 2 ^ (k + 1) - 1) → α × α × Bool,
      ValidFieldSidon F (2 ^ (2 * k) + 2 ^ (k + 1) - 1) f := by
  sorry

end SidonA394031
