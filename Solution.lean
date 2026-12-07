module

public import SidonA394031.PolyGF2
public import SidonA394031.CertData

public section

/-!
# Proved Solution for OEIS A394031 Lower Bounds, Exact `[N, K, 5]_2` Linear Codes, and the Infinite Family in `GF(2)^(4k+1)`

Self-contained, zero-Mathlib, zero-`sorry`, zero-`native_decide` proof of all
nine theorems advertised in `Challenge.lean`.

Verification uses:
- Exact Euclidean-domain polynomial quotient fields `GF(2)[X] / (p)` built in
  `SidonA394031/PolyGF2.lean`, certified irreducible by trial division up to
  degree `⌊m / 2⌋`.
- Pure algebraic characteristic-2 proofs of the Gold `x^3` APN property, the
  trace dichotomy for `D(G_{x^3})`, the multi-fiber lifting lemma, and the
  universal Subfield Gold Multi-Fiber infinite-family theorem.
- Compact kernel reflection (`rfl`) on the `O(r^2 + ∑ |S_i| + ∑ C(|S_i|, 2))`
  fiber certificates in `SidonA394031/CertData.lean` (never using `native_decide`).
-/

namespace SidonA394031

/-! ### Advertised public definitions (byte-identical to `Challenge.lean`) -/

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

/-! ### Part 1: Abstract characteristic-2 field theory & Gold `x^3` trace dichotomy -/

section FieldTheory

variable {α : Type} (F : Char2Field α)

local notation "𝟘" => F.zero
local notation "𝟙" => F.one
local infixl:65 " ⊞ " => F.add
local infixl:70 " ⊠ " => F.mul

private theorem f_zero_add (a : α) : 𝟘 ⊞ a = a := by rw [F.add_comm, F.add_zero]
private theorem f_one_mul (a : α) : 𝟙 ⊠ a = a := by rw [F.mul_comm, F.mul_one]
private theorem f_right_distrib (a b c : α) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_add_cancel_left {a b c : α} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (F.add a) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_self, f_zero_add, f_zero_add] at h1
  exact h1

private theorem f_eq_of_add_eq_zero {a b : α} (h : a ⊞ b = 𝟘) : a = b := by
  apply f_add_cancel_left F (a := a); rw [F.add_self, h]

private theorem f_add_eq_iff (a b c : α) : a ⊞ b = c ↔ a = b ⊞ c := by
  constructor
  · intro h
    have h1 := congrArg (F.add b) h
    rw [F.add_comm a b, ← F.add_assoc, F.add_self, f_zero_add] at h1; exact h1
  · intro h; subst h; rw [F.add_comm b c, F.add_assoc, F.add_self, F.add_zero]

private theorem f_swapEq {u1 u2 u3 u4 : α} (h : u1 ⊞ u2 = u3 ⊞ u4) : u1 ⊞ u3 = u2 ⊞ u4 := by
  have ht := congrArg (fun t => t ⊞ u2 ⊞ u3) h
  have l : (u1 ⊞ u2) ⊞ u2 ⊞ u3 = u1 ⊞ u3 := by rw [F.add_assoc u1 u2 u2, F.add_self, F.add_zero]
  have r : (u3 ⊞ u4) ⊞ u2 ⊞ u3 = u2 ⊞ u4 := by
    rw [F.add_comm u3 u4, F.add_assoc u4 u3 u2, F.add_comm u3 u2,
        F.add_assoc u4 (u2 ⊞ u3) u3, F.add_assoc u2 u3 u3, F.add_self, F.add_zero, F.add_comm]
  rw [l, r] at ht; exact ht

private theorem f_mul_zero (a : α) : a ⊠ 𝟘 = 𝟘 := by
  have h : (a ⊠ 𝟘) ⊞ (a ⊠ 𝟘) = a ⊠ 𝟘 := by rw [← F.left_distrib, F.add_zero]
  rw [F.add_self] at h; exact h.symm

private theorem f_mul_eq_zero {a b : α} (h : a ⊠ b = 𝟘) : a = 𝟘 ∨ b = 𝟘 := by
  by_cases ha : a = 𝟘
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, f_one_mul, f_mul_zero] at h1
    exact h1

private theorem f_mul_ne_zero {a b : α} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a ⊠ b ≠ 𝟘 := by
  intro h; cases f_mul_eq_zero F h with | inl h1 => exact ha h1 | inr h2 => exact hb h2

private theorem f_inv_unique {a c : α} (h : c ⊠ a = 𝟙) : c = F.inv a := by
  have ha : a ≠ 𝟘 := by
    intro hz; subst hz; rw [f_mul_zero] at h; exact F.one_ne_zero h.symm
  have h1 := congrArg (fun t => t ⊠ F.inv a) h
  rw [F.mul_assoc, F.mul_inv_cancel a ha, F.mul_one, f_one_mul] at h1
  exact h1

private def fsq (a : α) : α := a ⊠ a
private def fcube (a : α) : α := a ⊠ (a ⊠ a)

private theorem f_sq_add (a b : α) : fsq F (a ⊞ b) = fsq F a ⊞ fsq F b := by
  simp only [fsq, F.left_distrib, f_right_distrib]
  rw [F.mul_comm b a, F.add_assoc (a ⊠ a), ← F.add_assoc (a ⊠ b) (a ⊠ b), F.add_self, f_zero_add]

private theorem f_sq_mul (a b : α) : fsq F (a ⊠ b) = fsq F a ⊠ fsq F b := by
  simp only [fsq]
  rw [F.mul_assoc a b (a ⊠ b), ← F.mul_assoc b a b, F.mul_comm b a, F.mul_assoc a b b, ← F.mul_assoc]

private theorem f_cube_add (a b : α) :
    fcube F (a ⊞ b) = fcube F a ⊞ (fsq F a ⊠ b) ⊞ (a ⊠ fsq F b) ⊞ fcube F b := by
  have h2 : (a ⊞ b) ⊠ (a ⊞ b) = (a ⊠ a) ⊞ (b ⊠ b) := f_sq_add F a b
  simp only [fcube, fsq]
  rw [h2, f_right_distrib, F.left_distrib, F.left_distrib, F.mul_comm b (a ⊠ a)]
  rw [F.add_assoc (a ⊠ (a ⊠ a)), ← F.add_assoc (a ⊠ (b ⊠ b)) ((a ⊠ a) ⊠ b),
      F.add_comm (a ⊠ (b ⊠ b)) ((a ⊠ a) ⊠ b), F.add_assoc ((a ⊠ a) ⊠ b),
      ← F.add_assoc, ← F.add_assoc]

private theorem f_cube_apn {x y x' y' : α}
    (hsum : x ⊞ y = x' ⊞ y') (hcub : fcube F x ⊞ fcube F y = fcube F x' ⊞ fcube F y')
    (hxy : x ≠ y) : (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  let u := x ⊞ y
  have hu : u ≠ 𝟘 := fun h => hxy (f_eq_of_add_eq_zero F h)
  have hy : y = x ⊞ u := by simp only [u]; rw [← F.add_assoc, F.add_self, f_zero_add]
  have hy' : y' = x' ⊞ u := by
    rw [show u = x' ⊞ y' from hsum, ← F.add_assoc, F.add_self, f_zero_add]
  have expand : ∀ z : α, fcube F z ⊞ fcube F (z ⊞ u) = (fsq F z ⊠ u) ⊞ (z ⊠ fsq F u) ⊞ fcube F u := by
    intro z; rw [f_cube_add F z u]; simp only [← F.add_assoc]; rw [F.add_self, f_zero_add]
  rw [hy, hy', expand x, expand x'] at hcub
  have h1 : (fsq F x ⊠ u) ⊞ (x ⊠ fsq F u) = (fsq F x' ⊠ u) ⊞ (x' ⊠ fsq F u) := by
    have := congrArg (fun t => t ⊞ fcube F u) hcub
    simp only [F.add_assoc, F.add_self, F.add_zero] at this; exact this
  have h2 : ((fsq F x ⊞ fsq F x') ⊞ ((x ⊞ x') ⊠ u)) ⊠ u = 𝟘 := by
    rw [f_right_distrib, f_right_distrib, F.mul_assoc (x ⊞ x') u u]
    change ((fsq F x ⊠ u) ⊞ (fsq F x' ⊠ u)) ⊞ ((x ⊞ x') ⊠ fsq F u) = 𝟘
    rw [f_right_distrib F x x' (fsq F u)]
    have rearr : ((fsq F x ⊠ u) ⊞ (fsq F x' ⊠ u)) ⊞ ((x ⊠ fsq F u) ⊞ (x' ⊠ fsq F u)) =
        ((fsq F x ⊠ u) ⊞ (x ⊠ fsq F u)) ⊞ ((fsq F x' ⊠ u) ⊞ (x' ⊠ fsq F u)) := by
      simp only [F.add_assoc]; congr 1
      rw [← F.add_assoc (fsq F x' ⊠ u), F.add_comm (fsq F x' ⊠ u) (x ⊠ fsq F u), F.add_assoc]
    rw [rearr, h1, F.add_self]
  have h3 : (fsq F x ⊞ fsq F x') ⊞ ((x ⊞ x') ⊠ u) = 𝟘 := by
    cases f_mul_eq_zero F h2 with | inl h => exact h | inr h => exact absurd h hu
  have h4 : (x ⊞ x') ⊠ (x ⊞ x' ⊞ u) = 𝟘 := by
    rw [F.left_distrib, show (x ⊞ x') ⊠ (x ⊞ x') = fsq F x ⊞ fsq F x' from f_sq_add F x x']
    exact h3
  cases f_mul_eq_zero F h4 with
  | inl heq =>
    have hxx : x = x' := f_eq_of_add_eq_zero F heq
    left; exact ⟨hxx, by rw [hy, hy', hxx]⟩
  | inr hsw =>
    have hx : x' = x ⊞ u := by
      have h' : x ⊞ x' = u := f_eq_of_add_eq_zero F hsw
      rw [F.add_comm x x'] at h'; exact (f_add_eq_iff F x' x u).mp h'
    right; exact ⟨by rw [hy', hx, F.add_assoc, F.add_self, F.add_zero], by rw [hy, hx]⟩

private theorem f_frob_zero (k : Nat) : frob F k 𝟘 = 𝟘 := by
  induction k with | zero => rfl | succ k ih => simp [frob, ih, f_mul_zero]

private theorem f_frob_one (k : Nat) : frob F k 𝟙 = 𝟙 := by
  induction k with | zero => rfl | succ k ih => simp [frob, ih, F.mul_one]

private theorem f_frob_add (k : Nat) (a b : α) : frob F k (a ⊞ b) = frob F k a ⊞ frob F k b := by
  induction k with | zero => rfl | succ k ih => simp only [frob, ih]; exact f_sq_add F _ _

private theorem f_frob_mul (k : Nat) (a b : α) : frob F k (a ⊠ b) = frob F k a ⊠ frob F k b := by
  induction k with | zero => rfl | succ k ih => simp only [frob, ih]; exact f_sq_mul F _ _

private theorem f_frob_add_idx (j k : Nat) (a : α) : frob F (j + k) a = frob F k (frob F j a) := by
  induction k with | zero => rfl | succ k ih => simp [frob, ih]

private theorem f_frob_inv {k : Nat} {a : α} (ha : frob F k a = a) (hne : a ≠ 𝟘) :
    frob F k (F.inv a) = F.inv a := by
  have h1 : frob F k (a ⊠ F.inv a) = 𝟙 := by rw [F.mul_inv_cancel a hne, f_frob_one]
  rw [f_frob_mul, ha] at h1
  have h2 := congrArg (F.mul (F.inv a)) h1
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a hne, f_one_mul, F.mul_one] at h2
  exact h2

private def ftrace : Nat → α → α
  | 0, _ => 𝟘
  | m + 1, x => ftrace m x ⊞ frob F m x

private theorem f_trace_add (m : Nat) (a b : α) : ftrace F m (a ⊞ b) = ftrace F m a ⊞ ftrace F m b := by
  induction m with
  | zero => simp [ftrace, F.add_zero]
  | succ m ih =>
    simp only [ftrace, ih, f_frob_add, F.add_assoc]; congr 1
    rw [← F.add_assoc (ftrace F m b), F.add_comm (ftrace F m b) (frob F m a), F.add_assoc]

private theorem f_trace_sq (m : Nat) (z : α) :
    ftrace F m (fsq F z) ⊞ ftrace F m z = frob F m z ⊞ z := by
  induction m with
  | zero => simp [ftrace, frob, F.add_self]
  | succ m ih =>
    have hf : ∀ i, frob F i (fsq F z) = frob F (i + 1) z := by
      intro i; induction i with | zero => rfl | succ i ihi => simp [frob, ihi]
    simp only [ftrace, hf]
    have rearr : (ftrace F m (fsq F z) ⊞ frob F (m + 1) z) ⊞ (ftrace F m z ⊞ frob F m z) =
        (ftrace F m (fsq F z) ⊞ ftrace F m z) ⊞ (frob F (m + 1) z ⊞ frob F m z) := by
      simp only [F.add_assoc]; congr 1
      rw [← F.add_assoc (frob F (m + 1) z), F.add_comm (frob F (m + 1) z) (ftrace F m z), F.add_assoc]
    rw [rearr, ih, F.add_comm (frob F (m + 1) z) (frob F m z), F.add_assoc (frob F m z),
        ← F.add_assoc z (frob F m z), F.add_comm z (frob F m z),
        F.add_assoc (frob F m z), ← F.add_assoc (frob F m z) (frob F m z),
        F.add_self, f_zero_add, F.add_comm z]

private theorem f_trace_sq_add_zero {m : Nat} (z : α) (hF : frob F m z = z) :
    ftrace F m (fsq F z ⊞ z) = 𝟘 := by
  rw [f_trace_add, f_trace_sq, hF, F.add_self]

private theorem f_trace_one (m : Nat) : ftrace F m 𝟙 = if m % 2 = 0 then 𝟘 else 𝟙 := by
  induction m with
  | zero => simp [ftrace]
  | succ m ih =>
    simp only [ftrace, ih, f_frob_one]
    by_cases hm : m % 2 = 0
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      simp [hm, h1, f_zero_add]
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp [hm, h1, F.add_self]

private def frelTrace (k : Nat) (x : α) : α := x ⊞ frob F k x

private theorem f_trace_double (k : Nat) (x : α) :
    ftrace F (2 * k) x = ftrace F k (frelTrace F k x) := by
  have hsplit : ∀ j, ftrace F (k + j) x = ftrace F k x ⊞ ftrace F j (frob F k x) := by
    intro j; induction j with
    | zero => simp [ftrace, F.add_zero]
    | succ j ih => rw [← Nat.add_assoc, ftrace, ih, ftrace, F.add_assoc, f_frob_add_idx]
  rw [show 2 * k = k + k by omega, hsplit k, ← f_trace_add]; rfl

private theorem f_relTrace_add (k : Nat) (a b : α) :
    frelTrace F k (a ⊞ b) = frelTrace F k a ⊞ frelTrace F k b := by
  simp only [frelTrace, f_frob_add, F.add_assoc]; congr 1
  rw [← F.add_assoc (frob F k a), F.add_comm (frob F k a) b, F.add_assoc]

private theorem f_relTrace_of_sub {k : Nat} {a : α} (ha : frob F k a = a) :
    frelTrace F k a = 𝟘 := by simp [frelTrace, ha, F.add_self]

private theorem f_relTrace_mul_sub {k : Nat} {a : α} (ha : frob F k a = a) (x : α) :
    frelTrace F k (x ⊠ a) = frelTrace F k x ⊠ a := by
  simp [frelTrace, f_frob_mul, ha, f_right_distrib]

private theorem f_cube_ratio {x y : α} (hxy : x ≠ y) :
    (fcube F x ⊞ fcube F y) ⊠ F.inv (fcube F (x ⊞ y)) =
      fsq F (x ⊠ F.inv (x ⊞ y)) ⊞ (x ⊠ F.inv (x ⊞ y)) ⊞ 𝟙 := by
  let u := x ⊞ y
  have hu : u ≠ 𝟘 := fun h => hxy (f_eq_of_add_eq_zero F h)
  have hu3 : fcube F u ≠ 𝟘 := f_mul_ne_zero F hu (f_mul_ne_zero F hu hu)
  have hy : y = x ⊞ u := by simp only [u]; rw [← F.add_assoc, F.add_self, f_zero_add]
  have hiu : u ⊠ F.inv u = 𝟙 := F.mul_inv_cancel u hu
  have hiu3 : fcube F (F.inv u) = F.inv (fcube F u) := by
    apply f_inv_unique F
    simp only [fcube]
    have hsq : (u ⊠ u) ⊠ (F.inv u ⊠ F.inv u) = 𝟙 := by
      rw [F.mul_assoc u u, ← F.mul_assoc u (F.inv u), hiu, f_one_mul, hiu]
    rw [F.mul_comm, F.mul_assoc u (u ⊠ u), ← F.mul_assoc (u ⊠ u) (F.inv u),
        F.mul_comm (u ⊠ u) (F.inv u), F.mul_assoc (F.inv u), hsq, F.mul_one, hiu]
  rw [← hiu3]
  have hnum : fcube F x ⊞ fcube F y = (fsq F x ⊠ u) ⊞ (x ⊠ fsq F u) ⊞ fcube F u := by
    rw [hy, f_cube_add F x u]; simp only [← F.add_assoc]; rw [F.add_self, f_zero_add]
  rw [hnum, f_right_distrib, f_right_distrib]
  have t1 : (fsq F x ⊠ u) ⊠ fcube F (F.inv u) = fsq F (x ⊠ F.inv u) := by
    rw [f_sq_mul]; simp only [fcube, fsq]
    rw [F.mul_assoc (x ⊠ x) u, ← F.mul_assoc u (F.inv u), hiu, f_one_mul]
  have t2 : (x ⊠ fsq F u) ⊠ fcube F (F.inv u) = x ⊠ F.inv u := by
    simp only [fcube, fsq]
    rw [F.mul_assoc x (u ⊠ u), ← F.mul_assoc (u ⊠ u) (F.inv u), F.mul_assoc u u (F.inv u), hiu,
        F.mul_one, ← F.mul_assoc u (F.inv u), hiu, f_one_mul]
  have t3 : fcube F u ⊠ fcube F (F.inv u) = 𝟙 := by rw [hiu3, F.mul_inv_cancel _ hu3]
  rw [t1, t2, t3]

private theorem f_graph_diff_trace {m : Nat} (hF : ∀ z, frob F m z = z) {x y : α} (hxy : x ≠ y) :
    ftrace F m ((fcube F x ⊞ fcube F y) ⊠ F.inv (fcube F (x ⊞ y))) =
      if m % 2 = 0 then 𝟘 else 𝟙 := by
  rw [f_cube_ratio F hxy, f_trace_add, f_trace_sq_add_zero F _ (hF _), f_zero_add, f_trace_one]

/-- Generic two-slice lifting theorem: if `A = {(x, x^3)}` and `B` is Sidon with
`D(A) ∩ D(B) = ∅`, then `(A × {false}) ∪ (B × {true})` is a Sidon set. -/
private theorem two_slice_sidon {inB : α × α → Prop}
    (hdisj : ∀ x y a b ya yb, x ≠ y → inB (a, ya) → inB (b, yb) →
      x ⊞ y = a ⊞ b → fcube F x ⊞ fcube F y = ya ⊞ yb → False)
    (hBsid : ∀ a1 y1 a2 y2 a3 y3 a4 y4,
      inB (a1, y1) → inB (a2, y2) → inB (a3, y3) → inB (a4, y4) →
      (a1, y1) ≠ (a2, y2) → (a1, y1) ≠ (a3, y3) → (a1, y1) ≠ (a4, y4) →
      (a2, y2) ≠ (a3, y3) → (a2, y2) ≠ (a4, y4) → (a3, y3) ≠ (a4, y4) →
      a1 ⊞ a2 = a3 ⊞ a4 → y1 ⊞ y2 = y3 ⊞ y4 → False)
    {p1 p2 p3 p4 : α × α × Bool}
    (hp1 : if p1.2.2 then inB (p1.1, p1.2.1) else p1.2.1 = fcube F p1.1)
    (hp2 : if p2.2.2 then inB (p2.1, p2.2.1) else p2.2.1 = fcube F p2.1)
    (hp3 : if p3.2.2 then inB (p3.1, p3.2.1) else p3.2.1 = fcube F p3.1)
    (hp4 : if p4.2.2 then inB (p4.1, p4.2.1) else p4.2.1 = fcube F p4.1)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h14 : p1 ≠ p4)
    (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4)
    (hzero : ptAdd F (ptAdd F p1 p2) (ptAdd F p3 p4) = (𝟘, 𝟘, false)) : False := by
  rcases p1 with ⟨a1, y1, b1⟩
  rcases p2 with ⟨a2, y2, b2⟩
  rcases p3 with ⟨a3, y3, b3⟩
  rcases p4 with ⟨a4, y4, b4⟩
  simp only [ptAdd, Prod.mk.injEq] at hzero
  have hsa : a1 ⊞ a2 = a3 ⊞ a4 := f_eq_of_add_eq_zero F hzero.1
  have hsy : y1 ⊞ y2 = y3 ⊞ y4 := f_eq_of_add_eq_zero F hzero.2.1
  have hsb : xor b1 b2 = xor b3 b4 := by
    have hb := hzero.2.2; cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp at hb ⊢
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp at hsb hp1 hp2 hp3 hp4
  · subst hp1 hp2 hp3 hp4
    rcases f_cube_apn F hsa hsy (fun h => h12 (by subst h; rfl)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h13 rfl
    · exact h14 rfl
  · subst hp1 hp2
    exact hdisj a1 a2 a3 a4 y3 y4 (fun h => h12 (by subst h; rfl)) hp3 hp4 hsa hsy
  · subst hp1 hp3
    exact hdisj a1 a3 a2 a4 y2 y4 (fun h => h13 (by subst h; rfl)) hp2 hp4
      (f_swapEq F hsa) (f_swapEq F hsy)
  · subst hp1 hp4
    exact hdisj a1 a4 a2 a3 y2 y3 (fun h => h14 (by subst h; rfl)) hp2 hp3
      (f_swapEq F (by rw [hsa, F.add_comm a3 a4])) (f_swapEq F (by rw [hsy, F.add_comm y3]))
  · subst hp2 hp3
    exact hdisj a2 a3 a1 a4 y1 y4 (fun h => h23 (by subst h; rfl)) hp1 hp4
      (f_swapEq F (by rw [F.add_comm a2 a1, hsa])) (f_swapEq F (by rw [F.add_comm (fcube F a2) y1, hsy]))
  · subst hp2 hp4
    exact hdisj a2 a4 a1 a3 y1 y3 (fun h => h24 (by subst h; rfl)) hp1 hp3
      (f_swapEq F (by rw [F.add_comm a2 a1, hsa, F.add_comm a3 a4]))
      (f_swapEq F (by rw [F.add_comm (fcube F a2) y1, hsy, F.add_comm y3]))
  · subst hp3 hp4
    exact hdisj a3 a4 a1 a2 y1 y2 (fun h => h34 (by subst h; rfl)) hp1 hp2 hsa.symm hsy.symm
  · exact hBsid a1 y1 a2 y2 a3 y3 a4 y4 hp1 hp2 hp3 hp4
      (fun h => h12 (by cases h; rfl)) (fun h => h13 (by cases h; rfl))
      (fun h => h14 (by cases h; rfl)) (fun h => h23 (by cases h; rfl))
      (fun h => h24 (by cases h; rfl)) (fun h => h34 (by cases h; rfl)) hsa hsy

/-! ### Part 2: Subfield Gold Multi-Fiber Construction (Theorem 1) -/

private theorem subfield_gold_of_gamma {k : Nat} (hk : k % 2 = 1)
    (γ : α) (hγ : frelTrace F k γ = 𝟙) (hF2k : ∀ z : α, frob F (2 * k) z = z)
    (eL : Fin (2 ^ (2 * k)) → α) (heL : ∀ i j, eL i = eL j → i = j)
    (eK : Fin (2 ^ k) → α) (heK_inj : ∀ i j, eK i = eK j → i = j)
    (heK_sub : ∀ i, frob F k (eK i) = eK i)
    (heK_zero : eK ⟨0, Nat.two_pow_pos k⟩ = 𝟘) :
    let M := 2 ^ (2 * k) + 2 ^ (k + 1) - 1
    let g : Fin M → α × α × Bool := fun i =>
      if h1 : i.val < 2 ^ (2 * k) then
        let x := eL ⟨i.val, h1⟩; (x, fcube F x, false)
      else if h2 : i.val < 2 ^ (2 * k) + 2 ^ k then
        let a := eK ⟨i.val - 2 ^ (2 * k), by omega⟩; (a, γ ⊠ fcube F a, true)
      else
        let a := eK ⟨i.val - (2 ^ (2 * k) + 2 ^ k) + 1, by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          have := i.isLt; omega⟩
        (a, (γ ⊠ fcube F a) ⊞ a, true)
    ValidFieldSidon F M g := by
  intro M g
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hposK : 0 < 2 ^ k := Nat.two_pow_pos k
  have heK_nz : ∀ j : Fin (2 ^ k), j.val ≠ 0 → eK j ≠ 𝟘 := by
    intro j hj hz
    rw [← heK_zero] at hz
    have := heK_inj j ⟨0, hposK⟩ hz
    exact hj (congrArg Fin.val this)
  have hg_inj : ∀ i j : Fin M, i ≠ j → g i ≠ g j := by
    intro i j hij heq
    apply hij; apply Fin.ext
    dsimp only [g] at heq
    by_cases hi1 : i.val < 2 ^ (2 * k) <;> by_cases hj1 : j.val < 2 ^ (2 * k)
    · simp only [hi1, hj1, ↓reduceDIte] at heq
      have h := congrArg Fin.val (heL ⟨i.val, hi1⟩ ⟨j.val, hj1⟩ (Prod.mk.inj heq).1)
      exact h
    · simp only [hi1, hj1, ↓reduceDIte] at heq
      by_cases hj2 : j.val < 2 ^ (2 * k) + 2 ^ k <;>
        (simp only [hj2, ↓reduceDIte] at heq; cases (Prod.mk.inj (Prod.mk.inj heq).2).2)
    · simp only [hi1, hj1, ↓reduceDIte] at heq
      by_cases hi2 : i.val < 2 ^ (2 * k) + 2 ^ k <;>
        (simp only [hi2, ↓reduceDIte] at heq; cases (Prod.mk.inj (Prod.mk.inj heq).2).2)
    · simp only [hi1, hj1, ↓reduceDIte] at heq
      by_cases hi2 : i.val < 2 ^ (2 * k) + 2 ^ k <;> by_cases hj2 : j.val < 2 ^ (2 * k) + 2 ^ k
      · simp only [hi2, hj2, ↓reduceDIte] at heq
        have h := congrArg Fin.val (heK_inj _ _ (Prod.mk.inj heq).1)
        simp only at h; omega
      · simp only [hi2, hj2, ↓reduceDIte] at heq
        have ha := (Prod.mk.inj heq).1
        have hy := (Prod.mk.inj (Prod.mk.inj heq).2).1
        rw [ha] at hy
        let ej := eK ⟨j.val - (2 ^ (2 * k) + 2 ^ k) + 1, by have := j.isLt; omega⟩
        have hhy : (γ ⊠ fcube F ej) ⊞ 𝟘 = (γ ⊠ fcube F ej) ⊞ ej := by
          rw [F.add_zero]; exact hy
        exact absurd (f_add_cancel_left F hhy).symm (heK_nz _ (by simp))
      · simp only [hi2, hj2, ↓reduceDIte] at heq
        have ha := (Prod.mk.inj heq).1
        have hy := (Prod.mk.inj (Prod.mk.inj heq).2).1
        rw [← ha] at hy
        let ei := eK ⟨i.val - (2 ^ (2 * k) + 2 ^ k) + 1, by have := i.isLt; omega⟩
        have hhy : (γ ⊠ fcube F ei) ⊞ 𝟘 = (γ ⊠ fcube F ei) ⊞ ei := by
          rw [F.add_zero]; exact hy.symm
        exact absurd (f_add_cancel_left F hhy).symm (heK_nz _ (by simp))
      · simp only [hi2, hj2, ↓reduceDIte] at heq
        have h := congrArg Fin.val (heK_inj _ _ (Prod.mk.inj heq).1)
        simp only at h; omega
  let inB : α × α → Prop := fun p =>
    frob F k p.1 = p.1 ∧ (p.2 = γ ⊠ fcube F p.1 ∨ p.2 = (γ ⊠ fcube F p.1) ⊞ p.1)
  have hmem : ∀ i : Fin M, if (g i).2.2 then inB ((g i).1, (g i).2.1) else (g i).2.1 = fcube F (g i).1 := by
    intro i; dsimp only [g]
    split
    · rfl
    · split
      · exact ⟨heK_sub _, Or.inl rfl⟩
      · exact ⟨heK_sub _, Or.inr rfl⟩
  have hdisj : ∀ x y a b ya yb, x ≠ y → inB (a, ya) → inB (b, yb) →
      x ⊞ y = a ⊞ b → fcube F x ⊞ fcube F y = ya ⊞ yb → False := by
    intro x y a b ya yb hxy ⟨ha, hya⟩ ⟨hb, hyb⟩ h1 h2
    dsimp only at ha hya hb hyb
    have hab : a ≠ b := fun heq => hxy (f_eq_of_add_eq_zero F (by rw [h1, heq, F.add_self]))
    have hLHS : ftrace F (2 * k) ((fcube F x ⊞ fcube F y) ⊠ F.inv (fcube F (x ⊞ y))) = 𝟘 := by
      rw [f_graph_diff_trace F hF2k hxy]; simp
    rw [h1, h2, f_trace_double] at hLHS
    have hs_sub : ∃ s, frob F k s = s ∧ ya ⊞ yb = (γ ⊠ (fcube F a ⊞ fcube F b)) ⊞ s := by
      rcases hya with rfl | rfl <;> rcases hyb with rfl | rfl
      · exact ⟨𝟘, f_frob_zero F k, by rw [F.left_distrib, F.add_zero]⟩
      · exact ⟨b, hb, by rw [F.left_distrib, F.add_assoc]⟩
      · exact ⟨a, ha, by rw [F.left_distrib, F.add_assoc, F.add_comm a (γ ⊠ fcube F b), ← F.add_assoc]⟩
      · refine ⟨a ⊞ b, by rw [f_frob_add, ha, hb], ?_⟩
        rw [F.left_distrib]; simp only [F.add_assoc]; congr 1
        rw [← F.add_assoc a, F.add_comm a (γ ⊠ fcube F b), F.add_assoc]
    rcases hs_sub with ⟨s, hs, hdy⟩
    let u := a ⊞ b
    have hu : u ≠ 𝟘 := fun h => hab (f_eq_of_add_eq_zero F h)
    have hu_sub : frob F k u = u := by simp only [u]; rw [f_frob_add, ha, hb]
    have hu3_sub : frob F k (fcube F u) = fcube F u := by simp only [fcube, f_frob_mul, hu_sub]
    have hiu3_sub : frob F k (F.inv (fcube F u)) = F.inv (fcube F u) :=
      f_frob_inv F hu3_sub (f_mul_ne_zero F hu (f_mul_ne_zero F hu hu))
    have hc_sub : frob F k (fcube F a ⊞ fcube F b) = fcube F a ⊞ fcube F b := by
      simp only [fcube, f_frob_add, f_frob_mul, ha, hb]
    have hsiu : frob F k (s ⊠ F.inv (fcube F u)) = s ⊠ F.inv (fcube F u) := by
      rw [f_frob_mul, hs, hiu3_sub]
    have hciu : frob F k ((fcube F a ⊞ fcube F b) ⊠ F.inv (fcube F u)) =
        (fcube F a ⊞ fcube F b) ⊠ F.inv (fcube F u) := by
      rw [f_frob_mul, hc_sub, hiu3_sub]
    have hrel : frelTrace F k ((ya ⊞ yb) ⊠ F.inv (fcube F u)) =
        (fcube F a ⊞ fcube F b) ⊠ F.inv (fcube F u) := by
      rw [hdy, f_right_distrib, f_relTrace_add, f_relTrace_of_sub F hsiu, F.add_zero,
          F.mul_assoc, f_relTrace_mul_sub F hciu, hγ, f_one_mul]
    rw [hrel, f_cube_ratio F hab, f_trace_add] at hLHS
    have hz_sub : frob F k (a ⊠ F.inv u) = a ⊠ F.inv u := by
      rw [f_frob_mul, ha, f_frob_inv F hu_sub hu]
    rw [f_trace_sq_add_zero F _ hz_sub, f_zero_add, f_trace_one] at hLHS
    have hodd : k % 2 ≠ 0 := by omega
    simp [hodd] at hLHS
    exact F.one_ne_zero hLHS
  have hBsid : ∀ a1 y1 a2 y2 a3 y3 a4 y4,
      inB (a1, y1) → inB (a2, y2) → inB (a3, y3) → inB (a4, y4) →
      (a1, y1) ≠ (a2, y2) → (a1, y1) ≠ (a3, y3) → (a1, y1) ≠ (a4, y4) →
      (a2, y2) ≠ (a3, y3) → (a2, y2) ≠ (a4, y4) → (a3, y3) ≠ (a4, y4) →
      a1 ⊞ a2 = a3 ⊞ a4 → y1 ⊞ y2 = y3 ⊞ y4 → False := by
    intro a1 y1 a2 y2 a3 y3 a4 y4 h1 h2 h3 h4 hd12 hd13 hd14 _ _ _ hsumA hsumY
    dsimp only [inB] at h1 h2 h3 h4
    have rel_y : ∀ a y, inB (a, y) → frelTrace F k y = fcube F a := by
      intro a y ⟨ha, hy⟩
      dsimp only at ha hy
      have hca : frob F k (fcube F a) = fcube F a := by simp only [fcube, f_frob_mul, ha]
      rcases hy with rfl | rfl
      · rw [f_relTrace_mul_sub F hca, hγ, f_one_mul]
      · rw [f_relTrace_add, f_relTrace_mul_sub F hca, hγ, f_one_mul, f_relTrace_of_sub F ha, F.add_zero]
    by_cases ha12 : a1 = a2
    · have ha34 : a3 = a4 := f_eq_of_add_eq_zero F (by rw [← hsumA, ha12, F.add_self])
      subst ha12 ha34
      have hy12 : y1 ⊞ y2 = a1 := by
        rcases h1.2 with rfl | rfl <;> rcases h2.2 with rfl | rfl
        · exact absurd rfl hd12
        · rw [← F.add_assoc, F.add_self, f_zero_add]
        · rw [F.add_comm _ (γ ⊠ fcube F a1), ← F.add_assoc, F.add_self, f_zero_add]
        · exact absurd rfl hd12
      have hy34 : y3 ⊞ y4 = a3 ∨ y3 ⊞ y4 = 𝟘 := by
        rcases h3.2 with rfl | rfl <;> rcases h4.2 with rfl | rfl
        · exact Or.inr (F.add_self _)
        · exact Or.inl (by rw [← F.add_assoc, F.add_self, f_zero_add])
        · exact Or.inl (by rw [F.add_comm _ (γ ⊠ fcube F a3), ← F.add_assoc, F.add_self, f_zero_add])
        · exact Or.inr (F.add_self _)
      rcases hy34 with h34 | h34
      · have ha13 : a1 = a3 := by rw [← hy12, hsumY, h34]
        subst ha13
        rcases h1.2 with rfl | rfl <;> rcases h3.2 with rfl | rfl <;> rcases h4.2 with rfl | rfl
        · exact hd13 rfl
        · exact hd13 rfl
        · exact hd14 rfl
        · have ha0 : a1 = 𝟘 := by rw [F.add_self] at h34; exact h34.symm
          exact hd12 (congrArg (Prod.mk a1) (f_eq_of_add_eq_zero F (hy12.trans ha0)))
        · have ha0 : a1 = 𝟘 := by rw [F.add_self] at h34; exact h34.symm
          exact hd12 (congrArg (Prod.mk a1) (f_eq_of_add_eq_zero F (hy12.trans ha0)))
        · exact hd14 rfl
        · exact hd13 rfl
        · exact hd13 rfl
      · rw [h34] at hsumY
        exact hd12 (congrArg (Prod.mk a1) (f_eq_of_add_eq_zero F hsumY))
    · have hcub : fcube F a1 ⊞ fcube F a2 = fcube F a3 ⊞ fcube F a4 := by
        have := congrArg (frelTrace F k) hsumY
        rw [f_relTrace_add, f_relTrace_add, rel_y _ _ h1, rel_y _ _ h2, rel_y _ _ h3, rel_y _ _ h4] at this
        exact this
      have no_same : ∀ {u v yu1 yu2 yv1 yv2 : α}, u ≠ v →
          (yu1 = γ ⊠ fcube F u ∨ yu1 = (γ ⊠ fcube F u) ⊞ u) →
          (yu2 = γ ⊠ fcube F u ∨ yu2 = (γ ⊠ fcube F u) ⊞ u) →
          (yv1 = γ ⊠ fcube F v ∨ yv1 = (γ ⊠ fcube F v) ⊞ v) →
          (yv2 = γ ⊠ fcube F v ∨ yv2 = (γ ⊠ fcube F v) ⊞ v) →
          yu1 ≠ yu2 → yu1 ⊞ yv1 = yu2 ⊞ yv2 → False := by
        intro u v yu1 yu2 yv1 yv2 huv hu1 hu2 hv1 hv2 hne hs
        have hdiff : yu1 ⊞ yu2 = yv1 ⊞ yv2 := f_swapEq F hs
        have hdu : yu1 ⊞ yu2 = u := by
          rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
          · exact absurd rfl hne
          · rw [← F.add_assoc, F.add_self, f_zero_add]
          · rw [F.add_comm _ (γ ⊠ fcube F u), ← F.add_assoc, F.add_self, f_zero_add]
          · exact absurd rfl hne
        rcases hv1 with rfl | rfl <;> rcases hv2 with rfl | rfl
        · rw [F.add_self] at hdiff; exact hne (f_eq_of_add_eq_zero F hdiff)
        · rw [← F.add_assoc, F.add_self, f_zero_add, hdu] at hdiff; exact huv hdiff
        · rw [F.add_comm _ (γ ⊠ fcube F v), ← F.add_assoc, F.add_self, f_zero_add, hdu] at hdiff; exact huv hdiff
        · rw [F.add_self] at hdiff; exact hne (f_eq_of_add_eq_zero F hdiff)
      rcases f_cube_apn F hsumA hcub ha12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact no_same ha12 h1.2 h3.2 h2.2 h4.2 (fun h => hd13 (congrArg (Prod.mk a1) h)) hsumY
      · exact no_same ha12 h1.2 h4.2 h2.2 h3.2 (fun h => hd14 (congrArg (Prod.mk a1) h)) (by rw [hsumY, F.add_comm])
  exact ⟨hg_inj, fun i j u v hij hiu hiv hju hjv huv hz =>
    two_slice_sidon F hdisj hBsid (hmem i) (hmem j) (hmem u) (hmem v)
      (hg_inj _ _ hij) (hg_inj _ _ hiu) (hg_inj _ _ hiv)
      (hg_inj _ _ hju) (hg_inj _ _ hjv) (hg_inj _ _ huv) hz⟩

end FieldTheory

/-- Elementary finite pigeonhole: no injection exists from `Fin n` to `Fin m` when `m < n`. -/
private theorem no_inj_fin_lt : ∀ {m n : Nat}, m < n → ∀ φ : Fin n → Fin m,
    (∀ i j, φ i = φ j → i = j) → False
  | 0, n, hlt, φ, _ => absurd (φ ⟨0, hlt⟩).isLt (by omega)
  | m + 1, 0, hlt, _, _ => by omega
  | m + 1, n + 1, hlt, φ, hinj => by
    let last : Fin (n + 1) := ⟨n, by omega⟩
    let ψ : Fin n → Fin m := fun i =>
      let y := φ ⟨i.val, by omega⟩
      have hne : y ≠ φ last := fun h => by
        have := congrArg Fin.val (hinj ⟨i.val, by omega⟩ last h); simp [last] at this; omega
      if hy : y.val < (φ last).val then ⟨y.val, by have := (φ last).isLt; omega⟩
      else ⟨y.val - 1, by
        have hyne : y.val ≠ (φ last).val := fun h => hne (Fin.ext h)
        have := y.isLt; omega⟩
    apply no_inj_fin_lt (m := m) (n := n) (by omega) ψ
    intro i j hij
    have hi_ne : φ ⟨i.val, by omega⟩ ≠ φ last := fun h => by
      have := congrArg Fin.val (hinj _ _ h); simp [last] at this; omega
    have hj_ne : φ ⟨j.val, by omega⟩ ≠ φ last := fun h => by
      have := congrArg Fin.val (hinj _ _ h); simp [last] at this; omega
    have hv := congrArg Fin.val hij
    by_cases hyi : (φ ⟨i.val, by omega⟩).val < (φ last).val <;>
    by_cases hyj : (φ ⟨j.val, by omega⟩).val < (φ last).val
    · simp only [ψ, hyi, hyj, ↓reduceDIte] at hv
      have := congrArg Fin.val (hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.ext hv))
      exact Fin.ext this
    · simp only [ψ, hyi, hyj, ↓reduceDIte] at hv
      have : (φ ⟨j.val, by omega⟩).val ≠ (φ last).val := fun h => hj_ne (Fin.ext h)
      omega
    · simp only [ψ, hyi, hyj, ↓reduceDIte] at hv
      have : (φ ⟨i.val, by omega⟩).val ≠ (φ last).val := fun h => hi_ne (Fin.ext h)
      omega
    · simp only [ψ, hyi, hyj, ↓reduceDIte] at hv
      have hi1 : (φ ⟨i.val, by omega⟩).val ≠ (φ last).val := fun h => hi_ne (Fin.ext h)
      have hj1 : (φ ⟨j.val, by omega⟩).val ≠ (φ last).val := fun h => hj_ne (Fin.ext h)
      have := congrArg Fin.val (hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (Fin.ext (by omega)))
      exact Fin.ext this

/-- **Subfield Gold Multi-Fiber Infinite-Family Theorem.**
Proved unconditionally over every characteristic-2 field `L` of size `2^(2k)`
(`k` odd) with Frobenius-fixed subfield `K` of size `2^k`. -/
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
  -- Construct β ∈ L \ K by finite pigeonhole (2^k < 2^(2k) for k ≥ 1)
  have hβ : ∃ β : α, frob F k β ≠ β := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ i : Fin (2 ^ (2 * k)), ∃ j : Fin (2 ^ k), eK j = eL i := by
      intro i
      apply heK_surj (eL i)
      apply Classical.byContradiction
      intro hne; exact hno ⟨eL i, hne⟩
    let φ : Fin (2 ^ (2 * k)) → Fin (2 ^ k) := fun i => Classical.choose (hall i)
    have hφ_inj : ∀ i j, φ i = φ j → i = j := by
      intro i j hij
      apply heL
      have hi := Classical.choose_spec (hall i)
      have hj := Classical.choose_spec (hall j)
      dsimp only [φ] at hij
      rw [← hi, ← hj, hij]
    have hlt : 2 ^ k < 2 ^ (2 * k) := Nat.pow_lt_pow_right (by omega) (by omega)
    exact no_inj_fin_lt hlt φ hφ_inj
  rcases hβ with ⟨β, hβ_ne⟩
  let c := F.add β (frob F k β)
  have hc_ne : c ≠ F.zero := fun h => hβ_ne (f_eq_of_add_eq_zero F h).symm
  have hc_sub : frob F k c = c := by
    simp only [c, f_frob_add, ← f_frob_add_idx, show k + k = 2 * k by omega, hF2k, F.add_comm]
  let γ := F.mul β (F.inv c)
  have hγ : frelTrace F k γ = F.one := by
    have hci : frob F k (F.inv c) = F.inv c := f_frob_inv F hc_sub hc_ne
    simp only [γ]
    rw [f_relTrace_mul_sub F hci β]
    exact F.mul_inv_cancel c hc_ne
  exact ⟨_, subfield_gold_of_gamma F hk γ hγ hF2k eL heL eK heK_inj heK_sub heK_zero⟩

/-! ### Part 3: Concrete `GF(2^m) = GF(2)[X] / (p)` field instance & encoding into `GF(2)^(2m+1)` -/

private abbrev GF2Elem (m : Nat) := { a : Poly // ptrim a = a ∧ a.length ≤ m }

private theorem gf2Elem_ext {m : Nat} {a b : GF2Elem m} (h : peq a.1 b.1) : a = b :=
  Subtype.ext (by rw [← a.2.1, ← b.2.1]; exact ptrim_eq_of_peq h)

private def mkGF2Field (m : Nat) (p : Poly) (hirr : isIrredBool p m = true) : Char2Field (GF2Elem m) :=
  have hirr' := hirr
  have hdp_pair : m ≥ 1 ∧ pdeg p = m + 1 := by
    simp only [isIrredBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hirr'
    exact hirr'.1
  have hm : m ≥ 1 := hdp_pair.1
  have hdp : pdeg p = m + 1 := hdp_pair.2
  have hp_ne : ptrim p ≠ [] := by intro hc; simp [pdeg, hc] at hdp
  { zero := ⟨[], rfl, by simp⟩
    one := ⟨[true], rfl, by simp; omega⟩
    add := fun a b => ⟨ptrim (padd a.1 b.1), ptrim_idemp _, by
      have h := pdeg_padd_le a.1 b.1
      have ha : pdeg a.1 ≤ m := by rw [pdeg, a.2.1]; exact a.2.2
      have hb : pdeg b.1 ≤ m := by rw [pdeg, b.2.1]; exact b.2.2
      change pdeg (padd a.1 b.1) ≤ m; omega⟩
    mul := fun a b => ⟨pmod (pmul a.1 b.1) p, pmod_trim _ hp_ne, by
      have h := pmod_deg_lt (pmul a.1 b.1) hp_ne
      rw [pdeg, pmod_trim _ hp_ne, hdp] at h; omega⟩
    inv := fun a => ⟨pmod (pgcdExt a.1 p).2.1 p, pmod_trim _ hp_ne, by
      have h := pmod_deg_lt (pgcdExt a.1 p).2.1 hp_ne
      rw [pdeg, pmod_trim _ hp_ne, hdp] at h; omega⟩
    add_comm := fun a b => gf2Elem_ext (peq_trans (peq_ptrim _) (peq_trans (padd_comm _ _) (peq_symm (peq_ptrim _))))
    add_assoc := fun a b c => gf2Elem_ext (by
      intro i; simp [pcoeff_ptrim, pcoeff_padd])
    add_zero := fun a => gf2Elem_ext (peq_trans (peq_ptrim _) (padd_nil_right _))
    add_self := fun a => gf2Elem_ext (peq_trans (peq_ptrim _) (padd_self _))
    mul_comm := fun a b => Subtype.ext (pmod_congr hp_ne (pmul_comm a.1 b.1))
    mul_assoc := fun a b c => Subtype.ext (by
      dsimp only
      rw [pmod_pmul_left _ _ _ hp_ne, pmod_pmul_right _ _ _ hp_ne]
      exact pmod_congr hp_ne (pmul_assoc a.1 b.1 c.1))
    mul_one := fun a => Subtype.ext (by
      dsimp only
      rw [pmod_congr hp_ne (pmul_one_right a.1)]
      exact pmod_eq_self hp_ne a.2.1 (by rw [pdeg, a.2.1, hdp]; have := a.2.2; omega))
    left_distrib := fun a b c => Subtype.ext (by
      dsimp only
      rw [pmod_congr hp_ne (pmul_congr_right a.1 (peq_ptrim _)),
          pmod_congr hp_ne (pmul_left_distrib a.1 b.1 c.1),
          pmod_padd _ _ _ hp_ne])
    one_ne_zero := fun h => by have := congrArg Subtype.val h; cases this
    mul_inv_cancel := fun a ha => Subtype.ext (by
      have hne : ptrim a.1 ≠ [] := by
        rw [a.2.1]; intro hc; exact ha (Subtype.ext hc)
      have hdeg : pdeg a.1 ≤ m := by simp only [pdeg, a.2.1]; exact a.2.2
      exact exists_inv_mod hirr hne hdeg) }

private theorem natToPoly_trim : ∀ n : Nat, ptrim (natToPoly n) = natToPoly n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [natToPoly_zero]; rfl
    | succ k =>
      rw [natToPoly_pos (by omega)]
      have hlt : (k + 1) / 2 < k + 1 := by omega
      have iht := ih ((k + 1) / 2) hlt
      simp only [ptrim, iht]
      cases h : natToPoly ((k + 1) / 2) with
      | nil =>
        have hz : (k + 1) / 2 = 0 := by
          by_cases h0 : (k + 1) / 2 = 0
          · exact h0
          · rw [natToPoly_pos (by omega)] at h; cases h
        have hk0 : k = 0 := by omega
        subst hk0; rfl
      | cons _ _ => rfl

private theorem natToPoly_len_le : ∀ (m n : Nat), n < 2 ^ m → (natToPoly n).length ≤ m
  | 0, n, h => by have : n = 0 := by simp at h; omega
                  subst this; rw [natToPoly_zero]; simp
  | m + 1, 0, _ => by rw [natToPoly_zero]; simp
  | m + 1, n + 1, h => by
    rw [natToPoly_pos (by omega), List.length_cons]
    have hdiv : (n + 1) / 2 < 2 ^ m := by rw [Nat.pow_succ] at h; omega
    have := natToPoly_len_le m ((n + 1) / 2) hdiv; omega

private theorem polyToNat_natToPoly : ∀ n : Nat, polyToNat (natToPoly n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [natToPoly_zero]; rfl
    | succ k =>
      rw [natToPoly_pos (by omega), polyToNat, ih ((k + 1) / 2) (by omega)]
      by_cases hp : (k + 1) % 2 = 1 <;> simp [hp] <;> omega

private def gfOfNat (m : Nat) (n : Nat) (h : n < 2 ^ m) : GF2Elem m :=
  ⟨natToPoly n, natToPoly_trim n, natToPoly_len_le m n h⟩

private theorem gfOfNat_inj (m : Nat) {i j : Fin (2 ^ m)}
    (h : gfOfNat m i.val i.isLt = gfOfNat m j.val j.isLt) : i = j := by
  have hv := congrArg (fun z => polyToNat z.1) h
  simp only [gfOfNat, polyToNat_natToPoly] at hv
  exact Fin.ext hv

/-- Linear squaring in `GF(2)[X]`: `(∑ c_i X^i)^2 = ∑ c_i X^{2i}` (zero duplication in `whnf`). -/
private def psq : Poly → Poly
  | [] => []
  | b :: r => b :: false :: psq r

private theorem psq_peq_pmul : ∀ (a : Poly), peq (psq a) (pmul a a)
  | [] => fun _ => rfl
  | b :: r => by
    intro i
    have h1 : peq (pmul (b :: r) (b :: r)) (padd (pmul [b] [b]) (false :: false :: pmul r r)) := by
      intro k
      have hdecomp : peq (b :: r) (padd [b] (false :: r)) := by
        intro j; cases j <;> simp [pcoeff_padd, pcoeff]
      rw [pmul_congr hdecomp hdecomp k,
          pmul_right_distrib [b] (false :: r) (padd [b] (false :: r)) k,
          pcoeff_padd,
          pmul_left_distrib [b] [b] (false :: r) k,
          pmul_left_distrib (false :: r) [b] (false :: r) k,
          pcoeff_padd, pcoeff_padd,
          pmul_comm (false :: r) [b] k]
      have hcancel : ∀ x y z : Bool, xor (xor x y) (xor y z) = xor x z := by
        intro x y z; cases x <;> cases y <;> cases z <;> rfl
      rw [hcancel]
      have hff : peq (pmul (false :: r) (false :: r)) (false :: false :: pmul r r) := by
        intro j
        rw [pmul_cons_false_right (false :: r) r j]
        cases j with
        | zero => rfl
        | succ j' =>
          change pcoeff (pmul (false :: r) r) j' = pcoeff (false :: pmul r r) j'
          rw [pmul_comm (false :: r) r j', pmul_cons_false_right r r j']
      rw [hff k, pcoeff_padd]
    rw [h1 i, pcoeff_padd]
    cases i with
    | zero => cases b <;> rfl
    | succ j =>
      cases j with
      | zero => cases b <;> rfl
      | succ j' =>
        change pcoeff (psq r) j' = xor (pcoeff (pmul [b] [b]) (j' + 2)) (pcoeff (pmul r r) j')
        have hb0 : pcoeff (pmul [b] [b]) (j' + 2) = false := by cases b <;> rfl
        rw [hb0, Bool.false_xor, psq_peq_pmul r j']

/-- Raw polynomial operations matching `mkGF2Field m p hirr` for fast `rfl` checking. -/
private def pfAdd (a b : Poly) : Poly := ptrim (padd a b)
private def pfMul (p a b : Poly) : Poly := pmod (pmul a b) p
private def pfCube (p a : Poly) : Poly := pfMul p a (pfMul p a a)
private def pfFrob (p : Poly) : Nat → Poly → Poly
  | 0, a => a
  | k + 1, a => pmod (psq (pfFrob p k a)) p
private def pfTrace (p : Poly) : Nat → Poly → Poly
  | 0, _ => []
  | m + 1, a => pfAdd (pfTrace p m a) (pfFrob p m a)

private theorem pfFrob_val {m : Nat} {p : Poly} (hirr : isIrredBool p m = true)
    (k : Nat) (a : GF2Elem m) : (frob (mkGF2Field m p hirr) k a).1 = pfFrob p k a.1 := by
  have hirr' := hirr
  simp only [isIrredBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hirr'
  have hp_ne : ptrim p ≠ [] := by intro hc; have := hirr'.1.2; simp [pdeg, hc] at this
  induction k with
  | zero => rfl
  | succ k ih =>
    change pmod (pmul (frob (mkGF2Field m p hirr) k a).1 (frob (mkGF2Field m p hirr) k a).1) p =
           pmod (psq (pfFrob p k a.1)) p
    rw [ih]
    exact pmod_congr hp_ne (peq_symm (psq_peq_pmul _))

private theorem pfTrace_val {m : Nat} {p : Poly} (hirr : isIrredBool p m = true)
    (k : Nat) (a : GF2Elem m) : (ftrace (mkGF2Field m p hirr) k a).1 = pfTrace p k a.1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ftrace, pfTrace, ← ih, ← pfFrob_val hirr k a]; rfl

private theorem frob_all_of_gen {m : Nat} {p : Poly} (hirr : isIrredBool p m = true)
    (hm2 : m ≥ 2) (hgen : pfFrob p m [false, true] = [false, true]) :
    ∀ z : GF2Elem m, frob (mkGF2Field m p hirr) m z = z := by
  let F := mkGF2Field m p hirr
  have hX_mem : ptrim [false, true] = [false, true] ∧ ([false, true] : Poly).length ≤ m :=
    ⟨rfl, by simp; omega⟩
  let X : GF2Elem m := ⟨[false, true], hX_mem⟩
  have hFX : frob F m X = X := Subtype.ext ((pfFrob_val hirr m X).trans hgen)
  have hirr' := hirr
  simp only [isIrredBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hirr'
  have hdp : pdeg p = m + 1 := hirr'.1.2
  have hp_ne : ptrim p ≠ [] := by intro hc; simp [pdeg, hc] at hdp
  have hind : ∀ (l : Poly) (ht : ptrim l = l) (hl : l.length ≤ m),
      frob F m ⟨l, ht, hl⟩ = ⟨l, ht, hl⟩ := by
    intro l ht hl
    induction l with
    | nil => exact f_frob_zero F m
    | cons b r ih =>
      have hrt : ptrim r = r := ptrim_tail ht
      have hrl : r.length ≤ m := by simp at hl; omega
      let re : GF2Elem m := ⟨r, hrt, hrl⟩
      let be : GF2Elem m := if b then F.one else F.zero
      have hdecomp : (⟨b :: r, ht, hl⟩ : GF2Elem m) = F.add be (F.mul X re) := by
        apply Subtype.ext
        have hXr : pmod (pmul [false, true] r) p = ptrim (false :: r) := by
          have hpm : peq (pmul [false, true] r) (false :: r) := by
            intro i
            rw [pmul_comm [false, true] r i, pmul_cons_false_right r [true] i]
            cases i with
            | zero => rfl
            | succ j => exact pmul_one_right r j
          rw [pmod_congr hp_ne hpm, pmod_congr hp_ne (peq_symm (peq_ptrim _))]
          apply pmod_eq_self hp_ne (ptrim_idemp _)
          rw [pdeg, ptrim_idemp, hdp]
          have := ptrim_length_le (false :: r); simp at hl this ⊢; omega
        change b :: r = ptrim (padd be.1 (pmod (pmul [false, true] r) p))
        rw [hXr, ← ht]
        apply ptrim_eq_of_peq
        intro i; rw [pcoeff_padd, pcoeff_ptrim]
        cases b <;> cases i <;> simp [be, F, mkGF2Field, pcoeff]
      rw [hdecomp, f_frob_add, f_frob_mul, hFX, ih hrt hrl]
      cases b
      · rw [show be = F.zero from rfl, f_frob_zero]
      · rw [show be = F.one from rfl, f_frob_one]
  intro z; exact hind z.1 z.2.1 z.2.2

/-- Homomorphic injection `GF(2^m) × GF(2^m) × Bool → (Fin (2m+1) → Bool)`. -/
private def encodePt (m : Nat) (q : GF2Elem m × GF2Elem m × Bool) : Fin (2 * m + 1) → Bool :=
  fun i =>
    if i.val < m then pcoeff q.1.1 i.val
    else if i.val < 2 * m then pcoeff q.2.1.1 (i.val - m)
    else q.2.2

private theorem encodePt_add {m : Nat} {p : Poly} (hirr : isIrredBool p m = true)
    (q1 q2 : GF2Elem m × GF2Elem m × Bool) :
    encodePt m (ptAdd (mkGF2Field m p hirr) q1 q2) = vecAdd (encodePt m q1) (encodePt m q2) := by
  funext i
  simp only [encodePt, vecAdd, ptAdd]
  split
  · exact (pcoeff_ptrim _ _).trans (pcoeff_padd _ _ _)
  · split
    · exact (pcoeff_ptrim _ _).trans (pcoeff_padd _ _ _)
    · rfl

private theorem encodePt_zero {m : Nat} {p : Poly} (hirr : isIrredBool p m = true) :
    encodePt m ((mkGF2Field m p hirr).zero, (mkGF2Field m p hirr).zero, false) = vecZero (2 * m + 1) := by
  funext i; simp only [encodePt, vecZero]
  split
  · rfl
  · split <;> rfl

private theorem encodePt_inj {m : Nat} {q1 q2 : GF2Elem m × GF2Elem m × Bool}
    (h : encodePt m q1 = encodePt m q2) : q1 = q2 := by
  rcases q1 with ⟨a1, y1, b1⟩; rcases q2 with ⟨a2, y2, b2⟩
  have ha : a1 = a2 := by
    apply gf2Elem_ext; intro i
    by_cases hi : i < m
    · have := congrFun h ⟨i, by omega⟩; simp [encodePt, hi] at this; exact this
    · rw [pcoeff_eq_false_of_ge_len (by have := a1.2.2; omega),
          pcoeff_eq_false_of_ge_len (by have := a2.2.2; omega)]
  have hy : y1 = y2 := by
    apply gf2Elem_ext; intro i
    by_cases hi : i < m
    · have := congrFun h ⟨m + i, by omega⟩
      have h1 : ¬ (m + i < m) := by omega
      have h2 : m + i < 2 * m := by omega
      simp [encodePt, h1, h2] at this; exact this
    · rw [pcoeff_eq_false_of_ge_len (by have := y1.2.2; omega),
          pcoeff_eq_false_of_ge_len (by have := y2.2.2; omega)]
  have hb : b1 = b2 := by
    have := congrFun h ⟨2 * m, by omega⟩
    have h1 : ¬ (2 * m < m) := by omega
    have h2 : ¬ (2 * m < 2 * m) := by omega
    simp [encodePt, h1, h2] at this; exact this
  subst ha hy hb; rfl

private theorem validSidon_of_field {m N : Nat} {p : Poly} (hirr : isIrredBool p m = true)
    {g : Fin N → GF2Elem m × GF2Elem m × Bool}
    (hv : ValidFieldSidon (mkGF2Field m p hirr) N g) :
    ValidSidonSet (2 * m + 1) N (fun i => encodePt m (g i)) := by
  refine ⟨fun i j hij heq => hv.1 i j hij (encodePt_inj heq),
          fun i j u v hij hiu hiv hju hjv huv hz => ?_⟩
  rw [← encodePt_add hirr, ← encodePt_add hirr, ← encodePt_add hirr, ← encodePt_zero hirr] at hz
  exact hv.2 i j u v hij hiu hiv hju hjv huv (encodePt_inj hz)

/-! ### Part 4: Multi-fiber certificate checker (`O(r^2 + ∑ |S_i| + ∑ C(|S_i|, 2))`) -/

private theorem list_isEmpty_iff {α : Type} {l : List α} : l.isEmpty = true ↔ l = [] := by
  cases l <;> simp

private theorem nodup_getElem_inj {α : Type} : ∀ {l : List α}, l.Nodup →
    ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j
  | [], _, _, _, hi, _, _ => by simp at hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: xs, hnd, 0, j + 1, _, hj, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq ▸ List.getElem_mem (l := xs) (by simp at hj; omega)) hnd.1
  | _ :: xs, hnd, i + 1, 0, hi, _, heq => by
    rw [List.nodup_cons] at hnd
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
    exact absurd (heq.symm ▸ List.getElem_mem (l := xs) (by simp at hi; omega)) hnd.1
  | _ :: xs, hnd, i + 1, j + 1, hi, hj, heq => by
    rw [List.nodup_cons] at hnd
    exact congrArg Nat.succ (nodup_getElem_inj hnd.2 (by simp at hi; omega) (by simp at hj; omega) heq)

private def isStrictSorted : List Nat → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x < y) ∧ isStrictSorted xs

private def insertStrict (d : Nat) : List Nat → Option (List Nat)
  | [] => if d == 0 then none else some [d]
  | x :: xs =>
    if d == 0 then none
    else if d < x then some (d :: x :: xs)
    else if d == x then none
    else match insertStrict d xs with
      | none => none
      | some ys => some (x :: ys)

private theorem insertStrict_spec {d : Nat} {xs ys : List Nat}
    (hs : isStrictSorted xs) (h : insertStrict d xs = some ys) :
    d ≠ 0 ∧ d ∉ xs ∧ isStrictSorted ys ∧ ∀ z, z ∈ ys ↔ z = d ∨ z ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    simp only [insertStrict] at h
    by_cases hd : d = 0
    · simp [hd] at h
    · simp [hd] at h; subst h
      exact ⟨hd, by simp, ⟨(fun _ hm => by cases hm), trivial⟩, by simp⟩
  | cons x xs ih =>
    rcases hs with ⟨hxlt, hss⟩
    simp only [insertStrict] at h
    by_cases hd : d = 0
    · simp [hd] at h
    · have hdb : (d == 0) = false := by simp [hd]
      rw [hdb] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : d < x
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
        refine ⟨hd, ?_, ⟨?_, hxlt, hss⟩, ?_⟩
        · intro hm; cases hm with
          | head => omega
          | tail _ hm' => have := hxlt d hm'; omega
        · intro y hy; cases hy with
          | head => exact hlt
          | tail _ hy' => have := hxlt y hy'; omega
        · intro z; constructor <;> intro hz <;> simpa [or_assoc] using hz
      · simp only [hlt, ↓reduceIte] at h
        by_cases heq : d = x
        · simp [heq] at h
        · have heb : (d == x) = false := by simp [heq]
          rw [heb] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
          cases hrec : insertStrict d xs with
          | none => rw [hrec] at h; cases h
          | some ys' =>
            rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
            rcases ih hss hrec with ⟨_, hnotin, hsys', hmem⟩
            refine ⟨hd, ?_, ⟨?_, hsys'⟩, ?_⟩
            · intro hm; cases hm with
              | head => exact heq rfl
              | tail _ hm' => exact hnotin hm'
            · intro y hy
              rw [hmem] at hy
              rcases hy with rfl | hy'
              · omega
              · exact hxlt y hy'
            · intro z; simp only [List.mem_cons, hmem]
              constructor
              · rintro (rfl | rfl | h)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr h)
              · rintro (rfl | rfl | h)
                · exact Or.inr (Or.inl rfl)
                · exact Or.inl rfl
                · exact Or.inr (Or.inr h)

private def allDistinctPosAux : List Nat → List Nat → Bool
  | [], _ => true
  | d :: ds, acc =>
    match insertStrict d acc with
    | none => false
    | some acc' => allDistinctPosAux ds acc'

private def allDistinctPos (l : List Nat) : Bool := allDistinctPosAux l []

private theorem allDistinctPosAux_spec : ∀ (l acc : List Nat),
    isStrictSorted acc → allDistinctPosAux l acc = true →
    (∀ d ∈ l, d ≠ 0 ∧ d ∉ acc) ∧ l.Nodup
  | [], _, _, _ => ⟨(fun _ hm => by cases hm), List.nodup_nil⟩
  | d :: ds, acc, hs, h => by
    simp only [allDistinctPosAux] at h
    cases hi : insertStrict d acc with
    | none => rw [hi] at h; cases h
    | some acc' =>
      rw [hi] at h
      rcases insertStrict_spec hs hi with ⟨hd0, hdnot, hs', hmem⟩
      rcases allDistinctPosAux_spec ds acc' hs' h with ⟨hds, hnd⟩
      refine ⟨?_, List.nodup_cons.mpr ⟨?_, hnd⟩⟩
      · intro x hx; cases hx with
        | head => exact ⟨hd0, hdnot⟩
        | tail _ hx' =>
          have ⟨hx0, hxnot⟩ := hds x hx'
          exact ⟨hx0, fun hm => hxnot ((hmem x).mpr (Or.inr hm))⟩
      · intro hdin
        have ⟨_, hnot⟩ := hds d hdin
        exact hnot ((hmem d).mpr (Or.inl rfl))

private theorem allDistinctPos_spec {l : List Nat} (h : allDistinctPos l = true) :
    (∀ d ∈ l, d ≠ 0) ∧ l.Nodup := by
  have ⟨h1, h2⟩ := allDistinctPosAux_spec l [] trivial h
  exact ⟨fun d hd => (h1 d hd).1, h2⟩

private def pxorNat (m a b : Nat) : Nat :=
  polyToNat (ptrim (padd (natToPolyBits m a) (natToPolyBits m b)))

private theorem pxorNat_lt {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    pxorNat m a b < 2 ^ m := by
  simp only [pxorNat, natToPolyBits_eq m a ha, natToPolyBits_eq m b hb]
  have hlen : (ptrim (padd (natToPoly a) (natToPoly b))).length ≤ m := by
    have h1 := pdeg_padd_le (natToPoly a) (natToPoly b)
    have h2 : pdeg (natToPoly a) ≤ m := by simp only [pdeg, natToPoly_trim]; exact natToPoly_len_le m a ha
    have h3 : pdeg (natToPoly b) ≤ m := by simp only [pdeg, natToPoly_trim]; exact natToPoly_len_le m b hb
    change pdeg (padd (natToPoly a) (natToPoly b)) ≤ m; omega
  have hlt := polyToNat_lt_pow (ptrim (padd (natToPoly a) (natToPoly b)))
  have hp := Nat.pow_le_pow_right (by omega : 0 < 2) hlen
  omega

private theorem pxorNat_eq_iff {m a b c d : Nat}
    (ha : a < 2 ^ m) (hb : b < 2 ^ m) (hc : c < 2 ^ m) (hd : d < 2 ^ m) :
    pxorNat m a b = pxorNat m c d ↔
      ptrim (padd (natToPoly a) (natToPoly b)) = ptrim (padd (natToPoly c) (natToPoly d)) := by
  simp only [pxorNat, natToPolyBits_eq m a ha, natToPolyBits_eq m b hb,
             natToPolyBits_eq m c hc, natToPolyBits_eq m d hd]
  constructor
  · intro h
    have := congrArg natToPoly h
    simp only [natToPoly_polyToNat (ptrim_idemp _)] at this
    exact this
  · intro h; rw [h]

private theorem pxorNat_zero_iff {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    pxorNat m a b = 0 ↔ a = b := by
  simp only [pxorNat, natToPolyBits_eq m a ha, natToPolyBits_eq m b hb]
  constructor
  · intro h
    have h1 : ptrim (padd (natToPoly a) (natToPoly b)) = [] := by
      have := congrArg natToPoly h
      simp only [natToPoly_polyToNat (ptrim_idemp _), natToPoly_zero] at this
      exact this
    have heq : peq (natToPoly a) (natToPoly b) := fun i => by
      have hi : pcoeff (padd (natToPoly a) (natToPoly b)) i = false := by
        rw [← pcoeff_ptrim, h1]; rfl
      rw [pcoeff_padd] at hi
      cases ha' : pcoeff (natToPoly a) i <;> cases hb' : pcoeff (natToPoly b) i <;> simp [ha', hb'] at hi ⊢
    have ht := ptrim_eq_of_peq heq
    rw [natToPoly_trim, natToPoly_trim] at ht
    have := congrArg polyToNat ht
    simpa [polyToNat_natToPoly] using this
  · intro h; subst h
    simp only [ptrim_eq_of_peq (padd_self _), ptrim, polyToNat]

private theorem pxorNat_comm (m a b : Nat) : pxorNat m a b = pxorNat m b a := by
  simp only [pxorNat]; congr 1; exact ptrim_eq_of_peq (padd_comm _ _)

private def pairDiffs (m : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => xs.map (pxorNat m x) ++ pairDiffs m xs

private def allFiberDiffs (m : Nat) : List (Nat × Nat × List Nat) → List Nat
  | [] => []
  | f :: fs => pairDiffs m f.2.2 ++ allFiberDiffs m fs

private def lookupInv (i j : Nat) : List (Nat × Nat × Nat) → Option Nat
  | [] => none
  | (u, v, c) :: rest => if u == i && v == j then some c else lookupInv i j rest

private def checkNoQuad (m : Nat) (af : List Nat) : Bool :=
  let r := af.length
  allFrom (fun i =>
    allFrom (fun j =>
      allFrom (fun u =>
        allFrom (fun v =>
          let ai := af.getD i 0
          let aj := af.getD j 0
          let au := af.getD u 0
          let av := af.getD v 0
          pxorNat m (pxorNat m ai aj) (pxorNat m au av) != 0)
          (u + 1) (r - (u + 1)))
        (j + 1) (r - (j + 1)))
      (i + 1) (r - (i + 1)))
    0 r

private def dotBool : List Bool → Poly → Bool
  | [], _ => false
  | _, [] => false
  | t :: ts, b :: bs => xor (t && b) (dotBool ts bs)

private def monomPoly : Nat → Poly
  | 0 => [true]
  | j + 1 => false :: monomPoly j

private theorem monomPoly_ne_nil : ∀ j, monomPoly j ≠ []
  | 0 => by simp [monomPoly]
  | _ + 1 => by simp [monomPoly]

private theorem monomPoly_trim : ∀ j, ptrim (monomPoly j) = monomPoly j
  | 0 => rfl
  | j + 1 => by
    simp only [monomPoly, ptrim, monomPoly_trim j]
    cases h : monomPoly j with
    | nil => exact absurd h (monomPoly_ne_nil j)
    | cons _ _ => rfl

private theorem monomPoly_len : ∀ j, (monomPoly j).length = j + 1
  | 0 => rfl
  | j + 1 => by simp [monomPoly, monomPoly_len j]

private theorem pcoeff_monomPoly : ∀ (j i : Nat), pcoeff (monomPoly j) i = decide (i = j)
  | 0, 0 => rfl
  | 0, i + 1 => by simp [monomPoly, pcoeff]
  | j + 1, 0 => by simp [monomPoly, pcoeff]
  | j + 1, i + 1 => by
    change pcoeff (monomPoly j) i = decide (i + 1 = j + 1)
    rw [pcoeff_monomPoly j i]
    by_cases h : i = j <;> simp [h]

private theorem pcoeff_rep_append : ∀ (off : Nat) (l : Poly) (i : Nat),
    pcoeff (List.replicate off false ++ l) i = if i < off then false else pcoeff l (i - off)
  | 0, l, i => by simp
  | off + 1, l, 0 => by simp [List.replicate_succ, pcoeff]
  | off + 1, l, i + 1 => by
    change pcoeff (List.replicate off false ++ l) i = if i + 1 < off + 1 then false else pcoeff l (i + 1 - (off + 1))
    rw [pcoeff_rep_append off l i]
    by_cases h : i < off
    · have h' : i + 1 < off + 1 := by omega
      simp [h, h']
    · have h' : ¬ (i + 1 < off + 1) := by omega
      simp [h, h']

private theorem f_trace_zero {α : Type} (F : Char2Field α) : ∀ m, ftrace F m F.zero = F.zero
  | 0 => rfl
  | m + 1 => by simp only [ftrace, f_trace_zero F m, f_frob_zero, F.add_zero]

private def checkTraceBasis (m : Nat) (p : Poly) (tb : List Bool) : Bool :=
  (tb.length == m) &&
  allFrom (fun j =>
    pfTrace p m (monomPoly j) == (if tb.getD j false then [true] else [])) 0 m

private theorem list_drop_getD : ∀ {l : List Bool} {off : Nat}, off < l.length →
    l.drop off = l.getD off false :: l.drop (off + 1)
  | [], _, h => by simp at h
  | x :: _, 0, _ => by simp
  | x :: xs, off + 1, h => by
    simp only [List.drop_succ_cons]
    have hget : (x :: xs).getD (off + 1) false = xs.getD off false := by
      simp [List.getD_eq_getElem?_getD]
    rw [hget]
    exact list_drop_getD (by simp at h; omega)

private theorem dotBool_trace_aux {m : Nat} {p : Poly} (hirr : isIrredBool p m = true)
    {tb : List Bool} (htb : checkTraceBasis m p tb = true) :
    ∀ (l : Poly) (off : Nat) (hl : off + l.length ≤ m),
      ftrace (mkGF2Field m p hirr) m
        ⟨ptrim (List.replicate off false ++ l), ptrim_idemp _,
          by have hle := ptrim_length_le (List.replicate off false ++ l)
             rw [List.length_append, List.length_replicate] at hle; omega⟩ =
        if dotBool (tb.drop off) l then (mkGF2Field m p hirr).one else (mkGF2Field m p hirr).zero
  | [], off, hl => by
    let F := mkGF2Field m p hirr
    have hz : (⟨ptrim (List.replicate off false ++ []), ptrim_idemp _,
        by have hle := ptrim_length_le (List.replicate off false ++ [])
           rw [List.length_append, List.length_replicate] at hle; omega⟩ : GF2Elem m) = F.zero := by
      apply Subtype.ext
      apply ptrim_nil_of_zero; intro i
      rw [pcoeff_rep_append]; split <;> rfl
    have hdot : dotBool (tb.drop off) [] = false := by cases tb.drop off <;> rfl
    rw [hz, hdot]; exact f_trace_zero F m
  | b :: r, off, hl => by
    let F := mkGF2Field m p hirr
    have htb' := htb
    simp only [checkTraceBasis, Bool.and_eq_true, beq_iff_eq] at htb'
    have hoff : off < m := by simp only [List.length_cons] at hl; omega
    have hdrop : tb.drop off = tb.getD off false :: tb.drop (off + 1) :=
      list_drop_getD (by rw [htb'.1]; exact hoff)
    let monE : GF2Elem m := ⟨monomPoly off, monomPoly_trim off, by rw [monomPoly_len]; omega⟩
    let headE : GF2Elem m := if b then monE else F.zero
    let tailE : GF2Elem m := ⟨ptrim (List.replicate (off + 1) false ++ r), ptrim_idemp _,
      by have hle := ptrim_length_le (List.replicate (off + 1) false ++ r)
         rw [List.length_append, List.length_replicate] at hle
         simp only [List.length_cons] at hl; omega⟩
    have hsplit : (⟨ptrim (List.replicate off false ++ (b :: r)), ptrim_idemp _,
        by have hle := ptrim_length_le (List.replicate off false ++ (b :: r))
           rw [List.length_append, List.length_replicate] at hle; omega⟩ : GF2Elem m) = F.add headE tailE := by
      apply gf2Elem_ext; intro i
      change pcoeff (ptrim (List.replicate off false ++ (b :: r))) i =
             pcoeff (ptrim (padd headE.1 tailE.1)) i
      rw [pcoeff_ptrim, pcoeff_ptrim, pcoeff_padd, pcoeff_ptrim,
          pcoeff_rep_append, pcoeff_rep_append]
      by_cases h1 : i < off
      · have h2 : i < off + 1 := by omega
        have hne : i ≠ off := by omega
        cases b <;> simp [headE, monE, F, mkGF2Field, h1, h2, pcoeff_monomPoly, hne, pcoeff]
      · by_cases h2 : i = off
        · subst h2
          cases b <;> simp [headE, monE, F, mkGF2Field, pcoeff_monomPoly, pcoeff]
        · have h3 : ¬ (i < off + 1) := by omega
          have hsub : i - off = (i - (off + 1)) + 1 := by omega
          cases b <;> simp [headE, monE, F, mkGF2Field, h1, h2, h3, hsub, pcoeff_monomPoly, pcoeff]
    have hmon : ftrace F m monE = if tb.getD off false then F.one else F.zero := by
      apply Subtype.ext
      rw [pfTrace_val hirr m monE]
      have hs := allFrom_spec htb'.2 (d := off) (by omega) (by omega)
      simp only [beq_iff_eq] at hs
      change pfTrace p m (monomPoly off) = _
      rw [hs]; cases tb.getD off false <;> rfl
    have hhead : ftrace F m headE = if (tb.getD off false && b) then F.one else F.zero := by
      cases b
      · simp [headE, f_trace_zero]
      · simp [headE, hmon]
    have htail : ftrace F m tailE = if dotBool (tb.drop (off + 1)) r then F.one else F.zero :=
      dotBool_trace_aux hirr htb r (off + 1) (by simp only [List.length_cons] at hl; omega)
    rw [hsplit]
    change ftrace F m (F.add headE tailE) = if dotBool (tb.drop off) (b :: r) then F.one else F.zero
    rw [f_trace_add F m headE tailE, hhead, htail, hdrop, dotBool]
    cases tb.getD off false && b <;> cases dotBool (tb.drop (off + 1)) r <;>
      simp [f_zero_add, F.add_zero, F.add_self]

private theorem dotBool_trace_eq {m : Nat} {p : Poly} (hirr : isIrredBool p m = true)
    {tb : List Bool} (htb : checkTraceBasis m p tb = true) (a : GF2Elem m) :
    ftrace (mkGF2Field m p hirr) m a =
      if dotBool tb a.1 then (mkGF2Field m p hirr).one else (mkGF2Field m p hirr).zero := by
  have h := dotBool_trace_aux hirr htb a.1 0 (by simpa using a.2.2)
  have ha : (⟨ptrim (List.replicate 0 false ++ a.1), ptrim_idemp _,
      by have hle := ptrim_length_le (List.replicate 0 false ++ a.1)
         rw [List.length_append, List.length_replicate] at hle
         have := a.2.2; omega⟩ : GF2Elem m) = a :=
    Subtype.ext (by simpa using a.2.1)
  rw [ha] at h; simpa using h

private def checkPairInv (m : Nat) (p : Poly) (tb : List Bool) (wantTr : Bool)
    (fibers : List (Nat × Nat × List Nat)) (invs : List (Nat × Nat × Nat)) : Bool :=
  let r := fibers.length
  let lim := 2 ^ m
  allFrom (fun i =>
    allFrom (fun j =>
      let fi := fibers.getD i (0, 0, [])
      let fj := fibers.getD j (0, 0, [])
      match lookupInv i j invs with
      | none => false
      | some c =>
        let da := pfAdd (natToPolyBits m fi.1) (natToPolyBits m fj.1)
        let cp := natToPolyBits m c
        (c < lim) &&
        (pfMul p cp (pfCube p da) == [true]) &&
        (dotBool tb (pfMul p (pfAdd (natToPolyBits m fi.2.1) (natToPolyBits m fj.2.1)) cp) == wantTr) &&
        fi.2.2.all (fun s => !dotBool tb (pfMul p (natToPolyBits m s) cp)) &&
        fj.2.2.all (fun s => !dotBool tb (pfMul p (natToPolyBits m s) cp)))
      (i + 1) (r - (i + 1)))
    0 r

private def checkMultiFiber (m : Nat) (polyNat : Nat) (tb : List Bool)
    (fibers : List (Nat × Nat × List Nat)) (invs : List (Nat × Nat × Nat)) : Bool :=
  let p := natToPolyBits (m + 1) polyNat
  let lim := 2 ^ m
  let wantTr : Bool := m % 2 == 0
  let af := fibers.map Prod.fst
  (m ≥ 2) &&
  (polyNat < 2 ^ (m + 1)) &&
  isIrredBool p m &&
  (pfFrob p m [false, true] == [false, true]) &&
  checkTraceBasis m p tb &&
  fibers.all (fun f => (f.1 < lim) && (f.2.1 < lim) && f.2.2.all (fun s => s < lim)) &&
  allDistinctPos (af.map (· + 1)) &&
  checkNoQuad m af &&
  checkPairInv m p tb wantTr fibers invs &&
  allDistinctPos (allFiberDiffs m fibers)

/-- Indexed flattened list tagging each point with `(fiberIdx, posInFiber, a, t, s)`. -/
private def flattenTagged : Nat → List (Nat × Nat × List Nat) → List (Nat × Nat × Nat × Nat × Nat)
  | _, [] => []
  | fi, (a, t, S) :: fs =>
    let rec go (pi : Nat) : List Nat → List (Nat × Nat × Nat × Nat × Nat)
      | [] => []
      | s :: ss => (fi, pi, a, t, s) :: go (pi + 1) ss
    go 0 S ++ flattenTagged (fi + 1) fs

private theorem pairDiffs_mem_of_lt {m : Nat} {S : List Nat} {p q : Nat}
    (hpq : p < q) (hq : q < S.length) :
    pxorNat m (S[p]'(by omega)) (S[q]'hq) ∈ pairDiffs m S := by
  induction S generalizing p q with
  | nil => simp at hq
  | cons x xs ih =>
    simp only [pairDiffs, List.mem_append, List.mem_map]
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        left
        refine ⟨xs[q']'(by simp at hq; omega), List.getElem_mem _, rfl⟩
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        right
        exact ih (by omega) (by simp at hq; omega)

private theorem pairDiffs_inj_of_nodup {m : Nat} {S : List Nat} (hnd : (pairDiffs m S).Nodup)
    {p1 q1 p2 q2 : Nat} (h1 : p1 < q1) (hq1 : q1 < S.length)
    (h2 : p2 < q2) (hq2 : q2 < S.length)
    (heq : pxorNat m (S[p1]'(by omega)) (S[q1]'hq1) = pxorNat m (S[p2]'(by omega)) (S[q2]'hq2)) :
    p1 = p2 ∧ q1 = q2 := by
  induction S generalizing p1 q1 p2 q2 with
  | nil => simp at hq1
  | cons x xs ih =>
    simp only [pairDiffs, List.nodup_append] at hnd
    rcases hnd with ⟨hmap_nd, hrec_nd, hdisj⟩
    cases p1 <;> cases p2
    · cases q1 with | zero => omega | succ q1' =>
      cases q2 with | zero => omega | succ q2' =>
        have hq1' : q1' < xs.length := by simp at hq1; omega
        have hq2' : q2' < xs.length := by simp at hq2; omega
        change pxorNat m x (xs[q1']'hq1') = pxorNat m x (xs[q2']'hq2') at heq
        have hidx : (xs.map (pxorNat m x))[q1']'(by simp; exact hq1') =
                    (xs.map (pxorNat m x))[q2']'(by simp; exact hq2') := by simpa using heq
        have heq_q := nodup_getElem_inj hmap_nd (by simp; exact hq1') (by simp; exact hq2') hidx
        exact ⟨rfl, by omega⟩
    · rename_i p2'
      cases q1 with | zero => omega | succ q1' =>
      cases q2 with | zero => omega | succ q2' =>
        have hm1 : pxorNat m x (xs[q1']'(by simp at hq1; omega)) ∈ xs.map (pxorNat m x) :=
          List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
        have hm2 : pxorNat m (xs[p2']'(by simp at hq2; omega)) (xs[q2']'(by simp at hq2; omega)) ∈ pairDiffs m xs :=
          pairDiffs_mem_of_lt (by omega) (by simp at hq2; omega)
        exact absurd heq (hdisj _ hm1 _ hm2)
    · rename_i p1'
      cases q1 with | zero => omega | succ q1' =>
      cases q2 with | zero => omega | succ q2' =>
        have hm1 : pxorNat m (xs[p1']'(by simp at hq1; omega)) (xs[q1']'(by simp at hq1; omega)) ∈ pairDiffs m xs :=
          pairDiffs_mem_of_lt (by omega) (by simp at hq1; omega)
        have hm2 : pxorNat m x (xs[q2']'(by simp at hq2; omega)) ∈ xs.map (pxorNat m x) :=
          List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
        exact absurd heq.symm (hdisj _ hm2 _ hm1)
    · rename_i p1' p2'
      cases q1 with | zero => omega | succ q1' =>
      cases q2 with | zero => omega | succ q2' =>
        have ⟨hp, hq⟩ := ih hrec_nd (by omega) (by simp at hq1; omega) (by omega) (by simp at hq2; omega) heq
        exact ⟨by omega, by omega⟩

private theorem allFiberDiffs_mem {m : Nat} : ∀ {fibers : List (Nat × Nat × List Nat)}
    {fi p q : Nat} (hfi : fi < fibers.length) (hpq : p < q) (hq : q < (fibers[fi]'hfi).2.2.length),
    pxorNat m ((fibers[fi]'hfi).2.2[p]'(by omega)) ((fibers[fi]'hfi).2.2[q]'hq) ∈ allFiberDiffs m fibers
  | [], _, _, _, hfi, _, _ => by simp at hfi
  | _ :: _, 0, _, _, _, hpq, hq => List.mem_append_left _ (pairDiffs_mem_of_lt hpq hq)
  | _ :: xs, fi' + 1, _, _, hfi, hpq, hq =>
    List.mem_append_right _ (allFiberDiffs_mem (fibers := xs) (by simp at hfi; omega) hpq hq)

private theorem allFiberDiffs_spec {m : Nat} {fibers : List (Nat × Nat × List Nat)}
    (hnd : (allFiberDiffs m fibers).Nodup)
    {f1 f2 p1 q1 p2 q2 : Nat}
    (hf1 : f1 < fibers.length) (hf2 : f2 < fibers.length)
    (h1 : p1 < q1) (hq1 : q1 < (fibers[f1]'hf1).2.2.length)
    (h2 : p2 < q2) (hq2 : q2 < (fibers[f2]'hf2).2.2.length)
    (heq : pxorNat m ((fibers[f1]'hf1).2.2[p1]'(by omega)) ((fibers[f1]'hf1).2.2[q1]'hq1) =
           pxorNat m ((fibers[f2]'hf2).2.2[p2]'(by omega)) ((fibers[f2]'hf2).2.2[q2]'hq2)) :
    f1 = f2 ∧ p1 = p2 ∧ q1 = q2 := by
  induction fibers generalizing f1 f2 with
  | nil => simp at hf1
  | cons hd tl ih =>
    simp only [allFiberDiffs, List.nodup_append] at hnd
    rcases hnd with ⟨hpd_nd, htl_nd, hdisj⟩
    cases f1 <;> cases f2
    · have ⟨hp, hq⟩ := pairDiffs_inj_of_nodup hpd_nd h1 hq1 h2 hq2 heq
      exact ⟨rfl, hp, hq⟩
    · rename_i f2'
      exact absurd heq (hdisj _ (pairDiffs_mem_of_lt h1 hq1) _
        (allFiberDiffs_mem (fibers := tl) (by simp at hf2; omega) h2 hq2))
    · rename_i f1'
      exact absurd heq.symm (hdisj _ (pairDiffs_mem_of_lt h2 hq2) _
        (allFiberDiffs_mem (fibers := tl) (by simp at hf1; omega) h1 hq1))
    · rename_i f1' f2'
      simp only [List.getElem_cons_succ] at hq1 hq2 heq
      have hres := ih htl_nd (by simp at hf1; exact hf1) (by simp at hf2; exact hf2) hq1 hq2 heq
      exact ⟨by omega, hres.2.1, hres.2.2⟩

private theorem allFiberDiffs_nonzero {m : Nat} {fibers : List (Nat × Nat × List Nat)}
    (hpos : ∀ d ∈ allFiberDiffs m fibers, d ≠ 0) {fi p q : Nat}
    (hfi : fi < fibers.length) (hpq : p < q) (hq : q < (fibers[fi]'hfi).2.2.length)
    (hpl : (fibers[fi]'hfi).2.2[p]'(by omega) < 2 ^ m)
    (hql : (fibers[fi]'hfi).2.2[q]'hq < 2 ^ m) :
    (fibers[fi]'hfi).2.2[p]'(by omega) ≠ (fibers[fi]'hfi).2.2[q]'hq := by
  intro heq
  exact hpos _ (allFiberDiffs_mem hfi hpq hq) ((pxorNat_zero_iff hpl hql).mpr heq)

private theorem flattenTagged_spec (base : Nat) (fibers : List (Nat × Nat × List Nat)) :
    (∀ idx (hi : idx < (flattenTagged base fibers).length),
      base ≤ ((flattenTagged base fibers)[idx]'hi).1 ∧
      ((flattenTagged base fibers)[idx]'hi).1 - base < fibers.length ∧
        ∃ (hfi : ((flattenTagged base fibers)[idx]'hi).1 - base < fibers.length)
          (hpi : ((flattenTagged base fibers)[idx]'hi).2.1 < (fibers[((flattenTagged base fibers)[idx]'hi).1 - base]'hfi).2.2.length),
          ((flattenTagged base fibers)[idx]'hi).2.2.1 = (fibers[((flattenTagged base fibers)[idx]'hi).1 - base]'hfi).1 ∧
          ((flattenTagged base fibers)[idx]'hi).2.2.2.1 = (fibers[((flattenTagged base fibers)[idx]'hi).1 - base]'hfi).2.1 ∧
          ((flattenTagged base fibers)[idx]'hi).2.2.2.2 = (fibers[((flattenTagged base fibers)[idx]'hi).1 - base]'hfi).2.2[((flattenTagged base fibers)[idx]'hi).2.1]'hpi) ∧
    (∀ i j (hi : i < (flattenTagged base fibers).length) (hj : j < (flattenTagged base fibers).length),
      ((flattenTagged base fibers)[i]'hi).1 = ((flattenTagged base fibers)[j]'hj).1 →
      ((flattenTagged base fibers)[i]'hi).2.1 = ((flattenTagged base fibers)[j]'hj).2.1 → i = j) := by
  have go_len : ∀ (fi a t pi0 : Nat) (S : List Nat),
      (flattenTagged.go fi a t pi0 S).length = S.length := by
    intro fi a t pi0 S
    induction S generalizing pi0 with
    | nil => rfl
    | cons _ _ ih => simp [flattenTagged.go, ih]
  have go_get : ∀ (fi a t pi0 : Nat) (S : List Nat) (k : Nat) (hk : k < (flattenTagged.go fi a t pi0 S).length),
      (flattenTagged.go fi a t pi0 S)[k]'hk =
        (fi, pi0 + k, a, t, S[k]'(by rw [← go_len fi a t pi0 S]; exact hk)) := by
    intro fi a t pi0 S
    induction S generalizing pi0 with
    | nil => intro k hk; simp [flattenTagged.go] at hk
    | cons s ss ih =>
      intro k hk
      cases k with
      | zero => simp [flattenTagged.go]
      | succ k' =>
        simp only [flattenTagged.go, List.getElem_cons_succ]
        rw [ih (pi0 + 1) k' (by simp [flattenTagged.go] at hk; omega),
            show pi0 + 1 + k' = pi0 + (k' + 1) by omega]
  induction fibers generalizing base with
  | nil => exact ⟨fun _ hi => by simp [flattenTagged] at hi, fun _ _ hi => by simp [flattenTagged] at hi⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, t, S⟩
    have hglen := go_len base a t 0 S
    have ⟨htl_mem, htl_inj⟩ := ih (base + 1)
    constructor
    · intro idx hi
      simp only [flattenTagged] at hi ⊢
      let P : Nat × Nat × Nat × Nat × Nat → Prop := fun e =>
        base ≤ e.1 ∧ e.1 - base < ((a, t, S) :: tl).length ∧
          ∃ (hfi : e.1 - base < ((a, t, S) :: tl).length)
            (hpi : e.2.1 < (((a, t, S) :: tl)[e.1 - base]'hfi).2.2.length),
            e.2.2.1 = (((a, t, S) :: tl)[e.1 - base]'hfi).1 ∧
            e.2.2.2.1 = (((a, t, S) :: tl)[e.1 - base]'hfi).2.1 ∧
            e.2.2.2.2 = (((a, t, S) :: tl)[e.1 - base]'hfi).2.2[e.2.1]'hpi
      change P ((flattenTagged.go base a t 0 S ++ flattenTagged (base + 1) tl)[idx]'hi)
      by_cases hlt : idx < (flattenTagged.go base a t 0 S).length
      · have he : (flattenTagged.go base a t 0 S ++ flattenTagged (base + 1) tl)[idx]'hi =
            (base, 0 + idx, a, t, S[idx]'(by omega)) := by
          rw [List.getElem_append_left hlt, go_get]
        rw [he]
        refine ⟨Nat.le_refl _, by simp, by simp, by simp; omega, by simp, by simp, by simp⟩
      · have hidx_tl : idx - (flattenTagged.go base a t 0 S).length < (flattenTagged (base + 1) tl).length := by
          rw [List.length_append] at hi; omega
        have he : (flattenTagged.go base a t 0 S ++ flattenTagged (base + 1) tl)[idx]'hi =
            (flattenTagged (base + 1) tl)[idx - (flattenTagged.go base a t 0 S).length]'hidx_tl :=
          List.getElem_append_right (by omega)
        rw [he]
        have htl := htl_mem (idx - (flattenTagged.go base a t 0 S).length) hidx_tl
        rcases htl with ⟨hge, hfl, hfi, hpi, ha, ht, hs⟩
        have hsub : ((flattenTagged (base + 1) tl)[idx - (flattenTagged.go base a t 0 S).length]'hidx_tl).1 - base =
            (((flattenTagged (base + 1) tl)[idx - (flattenTagged.go base a t 0 S).length]'hidx_tl).1 - (base + 1)) + 1 := by omega
        refine ⟨by omega, by simp; omega, by simp; omega, ?_, ?_, ?_, ?_⟩
        · simpa [hsub] using hpi
        · simpa [hsub] using ha
        · simpa [hsub] using ht
        · simpa [hsub] using hs
    · intro i j hi hj hfi_eq hpi_eq
      simp only [flattenTagged] at hi hj hfi_eq hpi_eq
      by_cases hli : i < (flattenTagged.go base a t 0 S).length <;>
      by_cases hlj : j < (flattenTagged.go base a t 0 S).length
      · rw [List.getElem_append_left hli, List.getElem_append_left hlj, go_get, go_get] at hpi_eq
        simp at hpi_eq; exact hpi_eq
      · have hjt : j - (flattenTagged.go base a t 0 S).length < (flattenTagged (base + 1) tl).length := by
          rw [List.length_append] at hj; omega
        rw [List.getElem_append_left hli, List.getElem_append_right (by omega), go_get] at hfi_eq
        have hge := (htl_mem (j - (flattenTagged.go base a t 0 S).length) hjt).1
        simp at hfi_eq; omega
      · have hit : i - (flattenTagged.go base a t 0 S).length < (flattenTagged (base + 1) tl).length := by
          rw [List.length_append] at hi; omega
        rw [List.getElem_append_right (by omega), List.getElem_append_left hlj, go_get] at hfi_eq
        have hge := (htl_mem (i - (flattenTagged.go base a t 0 S).length) hit).1
        simp at hfi_eq; omega
      · have hit : i - (flattenTagged.go base a t 0 S).length < (flattenTagged (base + 1) tl).length := by
          rw [List.length_append] at hi; omega
        have hjt : j - (flattenTagged.go base a t 0 S).length < (flattenTagged (base + 1) tl).length := by
          rw [List.length_append] at hj; omega
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hfi_eq hpi_eq
        have := htl_inj (i - (flattenTagged.go base a t 0 S).length) (j - (flattenTagged.go base a t 0 S).length)
          hit hjt hfi_eq hpi_eq
        omega

private def multiFiberMap (m : Nat) (polyNat : Nat) (fibers : List (Nat × Nat × List Nat))
    (hirr : isIrredBool (natToPoly polyNat) m = true)
    (hbnd : fibers.all (fun f => (f.1 < 2 ^ m) && (f.2.1 < 2 ^ m) && f.2.2.all (fun s => s < 2 ^ m)) = true)
    (M : Nat) (hM : M = 2 ^ m + (flattenTagged 0 fibers).length) :
    Fin M → (Fin (2 * m + 1) → Bool) :=
  let p := natToPoly polyNat
  let F := mkGF2Field m p hirr
  fun i =>
    if h1 : i.val < 2 ^ m then
      let x := gfOfNat m i.val h1
      encodePt m (x, fcube F x, false)
    else
      let idx := i.val - 2 ^ m
      have hidx : idx < (flattenTagged 0 fibers).length := by have := i.isLt; omega
      let e := (flattenTagged 0 fibers)[idx]'hidx
      have hspec := (flattenTagged_spec 0 fibers).1 idx hidx
      have hf_all := List.all_eq_true.mp hbnd
      have ha_lt : e.2.2.1 < 2 ^ m := by
        rcases hspec.2.2 with ⟨hfi, _, ha, _, _⟩
        have := hf_all _ (List.getElem_mem hfi)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        rw [ha]; exact this.1.1
      have ht_lt : e.2.2.2.1 < 2 ^ m := by
        rcases hspec.2.2 with ⟨hfi, _, _, ht, _⟩
        have := hf_all _ (List.getElem_mem hfi)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        rw [ht]; exact this.1.2
      have hs_lt : e.2.2.2.2 < 2 ^ m := by
        rcases hspec.2.2 with ⟨hfi, hpi, _, _, hs⟩
        have := hf_all _ (List.getElem_mem hfi)
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        rw [hs]; exact of_decide_eq_true (List.all_eq_true.mp this.2 _ (List.getElem_mem hpi))
      let ae := gfOfNat m e.2.2.1 ha_lt
      let te := gfOfNat m e.2.2.2.1 ht_lt
      let se := gfOfNat m e.2.2.2.2 hs_lt
      encodePt m (ae, F.add te se, true)

private theorem multiFiber_sound {m polyNat M : Nat} {tb : List Bool}
    {fibers : List (Nat × Nat × List Nat)}
    {invs : List (Nat × Nat × Nat)}
    (hchk : checkMultiFiber m polyNat tb fibers invs = true)
    (hM : M = 2 ^ m + (flattenTagged 0 fibers).length) :
    ∃ (hirr : isIrredBool (natToPoly polyNat) m = true)
      (hbnd : fibers.all (fun f => (f.1 < 2 ^ m) && (f.2.1 < 2 ^ m) && f.2.2.all (fun s => s < 2 ^ m)) = true),
      ValidSidonSet (2 * m + 1) M (multiFiberMap m polyNat fibers hirr hbnd M hM) := by
  have hchk' := hchk
  simp only [checkMultiFiber, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk'
  rcases hchk' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm2, hplt⟩, hirr0⟩, hgen0⟩, htb0⟩, hbnd⟩, haf_nd⟩, hnoq⟩, hpinv0⟩, hdiffs⟩
  have hpeq : natToPolyBits (m + 1) polyNat = natToPoly polyNat := natToPolyBits_eq _ _ hplt
  have hirr : isIrredBool (natToPoly polyNat) m = true := by rw [← hpeq]; exact hirr0
  have hgen : pfFrob (natToPoly polyNat) m [false, true] = [false, true] := by rw [← hpeq]; exact hgen0
  have htb : checkTraceBasis m (natToPoly polyNat) tb = true := by rw [← hpeq]; exact htb0
  have hpinv : checkPairInv m (natToPoly polyNat) tb (m % 2 == 0) fibers invs = true := by
    rw [← hpeq]; exact hpinv0
  refine ⟨hirr, hbnd, ?_⟩
  let p := natToPoly polyNat
  let F := mkGF2Field m p hirr
  have hFm : ∀ z : GF2Elem m, frob F m z = z := frob_all_of_gen hirr hm2 hgen
  have hf_all := List.all_eq_true.mp hbnd
  have ha_bnd : ∀ {i : Nat} (hi : i < fibers.length), (fibers[i]'hi).1 < 2 ^ m := fun hi => by
    have := hf_all _ (List.getElem_mem hi); simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1
  have ht_bnd : ∀ {i : Nat} (hi : i < fibers.length), (fibers[i]'hi).2.1 < 2 ^ m := fun hi => by
    have := hf_all _ (List.getElem_mem hi); simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
  have hs_bnd : ∀ {i s : Nat} (hi : i < fibers.length), s ∈ (fibers[i]'hi).2.2 → s < 2 ^ m := fun {_ s} hi hs => by
    have := hf_all _ (List.getElem_mem hi); simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact of_decide_eq_true (List.all_eq_true.mp this.2 s hs)
  have ⟨hd_pos, hd_nd⟩ := allDistinctPos_spec hdiffs
  have ⟨_, haf_nodup⟩ := allDistinctPos_spec haf_nd
  have ha_inj : ∀ {i j : Nat} (hi : i < fibers.length) (hj : j < fibers.length),
      (fibers[i]'hi).1 = (fibers[j]'hj).1 → i = j := by
    intro i j hi hj heq
    have hget : ((fibers.map Prod.fst).map (· + 1))[i]'(by simp; exact hi) =
                ((fibers.map Prod.fst).map (· + 1))[j]'(by simp; exact hj) := by
      simp [heq]
    exact nodup_getElem_inj haf_nodup (by simp; exact hi) (by simp; exact hj) hget
  have hno_quad : ∀ {i j u v : Nat} (hi : i < fibers.length) (hj : j < fibers.length)
      (hu : u < fibers.length) (hv : v < fibers.length),
      i ≠ j → i ≠ u → i ≠ v → j ≠ u → j ≠ v → u ≠ v →
      pxorNat m (pxorNat m (fibers[i]'hi).1 (fibers[j]'hj).1)
                (pxorNat m (fibers[u]'hu).1 (fibers[v]'hv).1) ≠ 0 := by
    have hord : ∀ {a b c d : Nat} (_ : a < b) (_ : b < c) (_ : c < d) (hd : d < fibers.length),
        pxorNat m (pxorNat m (fibers[a]'(by omega)).1 (fibers[b]'(by omega)).1)
                  (pxorNat m (fibers[c]'(by omega)).1 (fibers[d]'hd).1) ≠ 0 := by
      intro a b c d hab hbc hcd hd
      simp only [checkNoQuad, List.length_map] at hnoq
      have h1 := allFrom_spec hnoq (d := a) (by omega) (by omega)
      have h2 := allFrom_spec h1 (d := b) (by omega) (by omega)
      have h3 := allFrom_spec h2 (d := c) (by omega) (by omega)
      have h4 := allFrom_spec h3 (d := d) (by omega) (by omega)
      simp only [bne_iff_ne, ne_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (by omega : a < fibers.length),
        List.getElem?_eq_getElem (by omega : b < fibers.length),
        List.getElem?_eq_getElem (by omega : c < fibers.length),
        List.getElem?_eq_getElem hd, Option.map_some, Option.getD_some] at h4
      exact h4
    have hperm_eq : ∀ {x y z w : Nat}, x < 2 ^ m → y < 2 ^ m → z < 2 ^ m → w < 2 ^ m →
        peq (padd (padd (natToPoly x) (natToPoly y)) (padd (natToPoly z) (natToPoly w)))
            (natToPoly (pxorNat m (pxorNat m x y) (pxorNat m z w))) := by
      intro x y z w hx hy hz hw i
      have hxy := pxorNat_lt hx hy
      have hzw := pxorNat_lt hz hw
      have h1 : natToPoly (pxorNat m (pxorNat m x y) (pxorNat m z w)) =
          ptrim (padd (natToPoly (pxorNat m x y)) (natToPoly (pxorNat m z w))) := by
        rw [show pxorNat m (pxorNat m x y) (pxorNat m z w) =
              polyToNat (ptrim (padd (natToPolyBits m (pxorNat m x y)) (natToPolyBits m (pxorNat m z w)))) from rfl,
            natToPolyBits_eq m _ hxy, natToPolyBits_eq m _ hzw]
        exact natToPoly_polyToNat (ptrim_idemp _)
      have h2 : natToPoly (pxorNat m x y) = ptrim (padd (natToPoly x) (natToPoly y)) := by
        simp only [pxorNat, natToPolyBits_eq m x hx, natToPolyBits_eq m y hy]
        exact natToPoly_polyToNat (ptrim_idemp _)
      have h3 : natToPoly (pxorNat m z w) = ptrim (padd (natToPoly z) (natToPoly w)) := by
        simp only [pxorNat, natToPolyBits_eq m z hz, natToPolyBits_eq m w hw]
        exact natToPoly_polyToNat (ptrim_idemp _)
      rw [h1, h2, h3]
      simp only [pcoeff_ptrim, pcoeff_padd]
    have hzero_perm : ∀ {x1 x2 x3 x4 y1 y2 y3 y4 : Nat},
        x1 < 2 ^ m → x2 < 2 ^ m → x3 < 2 ^ m → x4 < 2 ^ m →
        y1 < 2 ^ m → y2 < 2 ^ m → y3 < 2 ^ m → y4 < 2 ^ m →
        (∀ i, xor (xor (pcoeff (natToPoly x1) i) (pcoeff (natToPoly x2) i))
                  (xor (pcoeff (natToPoly x3) i) (pcoeff (natToPoly x4) i)) =
              xor (xor (pcoeff (natToPoly y1) i) (pcoeff (natToPoly y2) i))
                  (xor (pcoeff (natToPoly y3) i) (pcoeff (natToPoly y4) i))) →
        pxorNat m (pxorNat m x1 x2) (pxorNat m x3 x4) = 0 →
        pxorNat m (pxorNat m y1 y2) (pxorNat m y3 y4) = 0 := by
      intro x1 x2 x3 x4 y1 y2 y3 y4 hx1 hx2 hx3 hx4 hy1 hy2 hy3 hy4 hbit hx
      have htx : ptrim (natToPoly (pxorNat m (pxorNat m x1 x2) (pxorNat m x3 x4))) = [] := by
        rw [hx, natToPoly_zero]; rfl
      have hty : peq (natToPoly (pxorNat m (pxorNat m y1 y2) (pxorNat m y3 y4))) [] := by
        intro i
        rw [← hperm_eq hy1 hy2 hy3 hy4 i]
        simp only [pcoeff_padd]
        rw [← hbit i]
        have := hperm_eq hx1 hx2 hx3 hx4 i
        simp only [pcoeff_padd] at this
        rw [this, ← pcoeff_ptrim, htx]
      have htn := congrArg polyToNat (ptrim_eq_of_peq hty)
      rw [natToPoly_trim, polyToNat_natToPoly] at htn
      exact htn
    have swap12 : ∀ a b c d, pxorNat m (pxorNat m a b) (pxorNat m c d) = 0 →
        pxorNat m (pxorNat m b a) (pxorNat m c d) = 0 :=
      fun a b c d h => by rw [pxorNat_comm m b a]; exact h
    have swap34 : ∀ a b c d, pxorNat m (pxorNat m a b) (pxorNat m c d) = 0 →
        pxorNat m (pxorNat m a b) (pxorNat m d c) = 0 :=
      fun a b c d h => by rw [pxorNat_comm m d c]; exact h
    have swap23 : ∀ {a b c d}, a < 2 ^ m → b < 2 ^ m → c < 2 ^ m → d < 2 ^ m →
        pxorNat m (pxorNat m a b) (pxorNat m c d) = 0 →
        pxorNat m (pxorNat m a c) (pxorNat m b d) = 0 :=
      fun {a b c d} ha hb hc hd => hzero_perm ha hb hc hd ha hc hb hd (fun k => by
        cases pcoeff (natToPoly a) k <;> cases pcoeff (natToPoly b) k <;>
        cases pcoeff (natToPoly c) k <;> cases pcoeff (natToPoly d) k <;> rfl)
    have hsort3 : ∀ {a b c d : Nat} (ha : a < fibers.length) (hb : b < fibers.length)
        (hc : c < fibers.length) (hd : d < fibers.length),
        b ≠ c → b ≠ d → c ≠ d → a < b → a < c → a < d →
        pxorNat m (pxorNat m (fibers[a]'ha).1 (fibers[b]'hb).1)
                  (pxorNat m (fibers[c]'hc).1 (fibers[d]'hd).1) ≠ 0 := by
      intro a b c d ha hb hc hd hbc hbd hcd hab hac had h0
      have ba := ha_bnd ha; have bb := ha_bnd hb; have bc := ha_bnd hc; have bd := ha_bnd hd
      by_cases h1 : b < c
      · by_cases h2 : c < d
        · exact hord hab h1 h2 hd h0
        · by_cases h3 : b < d
          · exact hord hab h3 (by omega) hc (swap34 _ _ _ _ h0)
          · exact hord had (by omega) h1 hc (swap23 ba bb bd bc (swap34 _ _ _ _ h0))
      · by_cases h2 : b < d
        · exact hord hac (by omega) h2 hd (swap23 ba bb bc bd h0)
        · by_cases h3 : c < d
          · exact hord hac h3 (by omega) hb (swap34 _ _ _ _ (swap23 ba bb bc bd h0))
          · exact hord had (by omega) (by omega) hb (swap23 ba bc bd bb (swap34 _ _ _ _ (swap23 ba bb bc bd h0)))
    intro i j u v hi hj hu hv hij hiu hiv hju hjv huv hz
    have bi := ha_bnd hi; have bj := ha_bnd hj; have bu := ha_bnd hu; have bv := ha_bnd hv
    by_cases h1 : i < j ∧ i < u ∧ i < v
    · exact hsort3 hi hj hu hv hju hjv huv h1.1 h1.2.1 h1.2.2 hz
    · by_cases h2 : j < i ∧ j < u ∧ j < v
      · exact hsort3 hj hi hu hv hiu hiv huv h2.1 h2.2.1 h2.2.2 (swap12 _ _ _ _ hz)
      · by_cases h3 : u < i ∧ u < j ∧ u < v
        · exact hsort3 hu hi hj hv hij hiv hjv h3.1 h3.2.1 h3.2.2
            (swap12 _ _ _ _ (swap23 bi bj bu bv hz))
        · have h4 : v < i ∧ v < j ∧ v < u := by omega
          exact hsort3 hv hi hj hu hij hiu hju h4.1 h4.2.1 h4.2.2
            (swap12 _ _ _ _ (swap23 bi bj bv bu (swap34 _ _ _ _ hz)))
  -- Fiber-pair trace/inverse property
  have hpair_tr : ∀ {i j : Nat} (hi : i < fibers.length) (hj : j < fibers.length) (hij : i ≠ j)
      {si sj : Nat} (hsi : si ∈ (fibers[i]'hi).2.2) (hsj : sj ∈ (fibers[j]'hj).2.2)
      (hai : (fibers[i]'hi).1 < 2 ^ m) (haj : (fibers[j]'hj).1 < 2 ^ m)
      (hti : (fibers[i]'hi).2.1 < 2 ^ m) (htj : (fibers[j]'hj).2.1 < 2 ^ m)
      (hsil : si < 2 ^ m) (hsjl : sj < 2 ^ m),
      ftrace F m (F.mul (F.add (F.add (gfOfNat m _ hti) (gfOfNat m _ hsil))
                               (F.add (gfOfNat m _ htj) (gfOfNat m _ hsjl)))
                        (F.inv (fcube F (F.add (gfOfNat m _ hai) (gfOfNat m _ haj))))) =
        if m % 2 = 0 then F.one else F.zero := by
    have hlt_case : ∀ {i j : Nat} (hi : i < fibers.length) (hj : j < fibers.length) (hij : i < j)
        {si sj : Nat} (hsi : si ∈ (fibers[i]'hi).2.2) (hsj : sj ∈ (fibers[j]'hj).2.2)
        (hai : (fibers[i]'hi).1 < 2 ^ m) (haj : (fibers[j]'hj).1 < 2 ^ m)
        (hti : (fibers[i]'hi).2.1 < 2 ^ m) (htj : (fibers[j]'hj).2.1 < 2 ^ m)
        (hsil : si < 2 ^ m) (hsjl : sj < 2 ^ m),
        ftrace F m (F.mul (F.add (F.add (gfOfNat m _ hti) (gfOfNat m _ hsil))
                                 (F.add (gfOfNat m _ htj) (gfOfNat m _ hsjl)))
                          (F.inv (fcube F (F.add (gfOfNat m _ hai) (gfOfNat m _ haj))))) =
          if m % 2 = 0 then F.one else F.zero := by
      intro i j hi hj hij si sj hsi hsj hai haj hti htj hsil hsjl
      simp only [checkPairInv] at hpinv
      have h1 := allFrom_spec hpinv (d := i) (by omega) (by omega)
      have h2 := allFrom_spec h1 (d := j) (by omega) (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
                 List.getElem?_eq_getElem hj, Option.getD_some] at h2
      cases hl : lookupInv i j invs with
      | none => rw [hl] at h2; cases h2
      | some c =>
        rw [hl] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
        rcases h2 with ⟨⟨⟨⟨hclt, hcinv⟩, htr_t⟩, htr_si⟩, htr_sj⟩
        rw [natToPolyBits_eq m c hclt, natToPolyBits_eq m _ hai, natToPolyBits_eq m _ haj] at hcinv
        rw [natToPolyBits_eq m c hclt, natToPolyBits_eq m _ hti, natToPolyBits_eq m _ htj] at htr_t
        let ce : GF2Elem m := gfOfNat m c hclt
        let ai := gfOfNat m _ hai; let aj := gfOfNat m _ haj
        let ti := gfOfNat m _ hti; let tj := gfOfNat m _ htj
        let sei := gfOfNat m si hsil; let sej := gfOfNat m sj hsjl
        have hc_eq : ce = F.inv (fcube F (F.add ai aj)) :=
          f_inv_unique F (Subtype.ext hcinv)
        change ftrace F m (F.mul (F.add (F.add ti sei) (F.add tj sej)) (F.inv (fcube F (F.add ai aj)))) = _
        rw [← hc_eq]
        have hrearr : F.add (F.add ti sei) (F.add tj sej) = F.add (F.add ti tj) (F.add sei sej) := by
          simp only [F.add_assoc]; congr 1
          rw [← F.add_assoc sei, F.add_comm sei tj, F.add_assoc]
        rw [hrearr, f_right_distrib F (F.add ti tj) (F.add sei sej) ce,
            f_right_distrib F sei sej ce, f_trace_add, f_trace_add]
        have hti_tj : ftrace F m (F.mul (F.add ti tj) ce) = if m % 2 = 0 then F.one else F.zero := by
          rw [dotBool_trace_eq hirr htb]
          change (if dotBool tb (pfMul p (pfAdd (natToPoly _) (natToPoly _)) (natToPoly c)) then F.one else F.zero) = _
          rw [htr_t]; by_cases hm : m % 2 = 0 <;> simp [hm]
        have hnot : ∀ {b : Bool}, (!b) = true → b = false := by
          intro b hb; cases b with
          | false => rfl
          | true => exact Bool.noConfusion hb
        have hsi0 : ftrace F m (F.mul sei ce) = F.zero := by
          rw [dotBool_trace_eq hirr htb]
          have hs' : dotBool tb (pfMul p (natToPolyBits m si) (natToPolyBits m c)) = false :=
            hnot (List.all_eq_true.mp htr_si si hsi)
          rw [natToPolyBits_eq m si hsil, natToPolyBits_eq m c hclt] at hs'
          change (if dotBool tb (pfMul p (natToPoly si) (natToPoly c)) then F.one else F.zero) = F.zero
          rw [hs']; rfl
        have hsj0 : ftrace F m (F.mul sej ce) = F.zero := by
          rw [dotBool_trace_eq hirr htb]
          have hs' : dotBool tb (pfMul p (natToPolyBits m sj) (natToPolyBits m c)) = false :=
            hnot (List.all_eq_true.mp htr_sj sj hsj)
          rw [natToPolyBits_eq m sj hsjl, natToPolyBits_eq m c hclt] at hs'
          change (if dotBool tb (pfMul p (natToPoly sj) (natToPoly c)) then F.one else F.zero) = F.zero
          rw [hs']; rfl
        rw [hti_tj, hsi0, hsj0, F.add_zero, F.add_zero]
    intro i j hi hj hij si sj hsi hsj hai haj hti htj hsil hsjl
    by_cases hlt : i < j
    · exact hlt_case hi hj hlt hsi hsj hai haj hti htj hsil hsjl
    · have hgt : j < i := by omega
      have h := hlt_case hj hi hgt hsj hsi haj hai htj hti hsjl hsil
      rw [F.add_comm (F.add (gfOfNat m _ hti) (gfOfNat m _ hsil)), F.add_comm (gfOfNat m _ hai)]
      exact h
  -- Build field-level map g matching multiFiberMap via encodePt
  let g : Fin M → GF2Elem m × GF2Elem m × Bool := fun i =>
    if h1 : i.val < 2 ^ m then
      let x := gfOfNat m i.val h1; (x, fcube F x, false)
    else
      let idx := i.val - 2 ^ m
      have hidx : idx < (flattenTagged 0 fibers).length := by have := i.isLt; omega
      let e := (flattenTagged 0 fibers)[idx]'hidx
      have hspec := (flattenTagged_spec 0 fibers).1 idx hidx
      have ha_lt : e.2.2.1 < 2 ^ m := by
        rcases hspec.2.2 with ⟨hfi, _, ha, _, _⟩; rw [ha]; exact ha_bnd hfi
      have ht_lt : e.2.2.2.1 < 2 ^ m := by
        rcases hspec.2.2 with ⟨hfi, _, _, ht, _⟩; rw [ht]; exact ht_bnd hfi
      have hs_lt : e.2.2.2.2 < 2 ^ m := by
        rcases hspec.2.2 with ⟨hfi, hpi, _, _, hs⟩; rw [hs]; exact hs_bnd hfi (List.getElem_mem hpi)
      (gfOfNat m e.2.2.1 ha_lt, F.add (gfOfNat m e.2.2.2.1 ht_lt) (gfOfNat m e.2.2.2.2 hs_lt), true)
  have hmap_eq : multiFiberMap m polyNat fibers hirr hbnd M hM = fun i => encodePt m (g i) := by
    funext i; simp only [multiFiberMap, g]; split <;> rfl
  rw [hmap_eq]
  apply validSidon_of_field hirr
  have hgf_eq_nat : ∀ {a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m),
      gfOfNat m a ha = gfOfNat m b hb → a = b := by
    intro a b ha hb h; exact congrArg Fin.val (gfOfNat_inj m (i := ⟨a, ha⟩) (j := ⟨b, hb⟩) h)
  have hgf_add_pxor : ∀ {a b c d : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) (hc : c < 2 ^ m) (hd : d < 2 ^ m),
      F.add (gfOfNat m a ha) (gfOfNat m b hb) = F.add (gfOfNat m c hc) (gfOfNat m d hd) →
      pxorNat m a b = pxorNat m c d := by
    intro a b c d ha hb hc hd h
    exact (pxorNat_eq_iff ha hb hc hd).mpr (congrArg Subtype.val h)
  -- Helper predicate `inB` recording exact fiber & slot indices
  let inB : GF2Elem m × GF2Elem m → Prop := fun q =>
    ∃ (fi pi : Nat) (hfi : fi < fibers.length) (hpi : pi < (fibers[fi]'hfi).2.2.length)
      (ha : (fibers[fi]'hfi).1 < 2 ^ m) (ht : (fibers[fi]'hfi).2.1 < 2 ^ m)
      (hs : (fibers[fi]'hfi).2.2[pi]'hpi < 2 ^ m),
      q.1 = gfOfNat m _ ha ∧ q.2 = F.add (gfOfNat m _ ht) (gfOfNat m _ hs)
  have hg_inj : ∀ i j : Fin M, i ≠ j → g i ≠ g j := by
    intro i j hij heq; apply hij; apply Fin.ext
    dsimp only [g] at heq
    by_cases hi1 : i.val < 2 ^ m <;> by_cases hj1 : j.val < 2 ^ m
    · simp only [hi1, hj1, ↓reduceDIte] at heq
      exact hgf_eq_nat hi1 hj1 (Prod.mk.inj heq).1
    · simp only [hi1, hj1, ↓reduceDIte] at heq
      cases (Prod.mk.inj (Prod.mk.inj heq).2).2
    · simp only [hi1, hj1, ↓reduceDIte] at heq
      cases (Prod.mk.inj (Prod.mk.inj heq).2).2
    · simp only [hi1, hj1, ↓reduceDIte] at heq
      have hi' : i.val - 2 ^ m < (flattenTagged 0 fibers).length := by have := i.isLt; omega
      have hj' : j.val - 2 ^ m < (flattenTagged 0 fibers).length := by have := j.isLt; omega
      have hsi := (flattenTagged_spec 0 fibers).1 (i.val - 2 ^ m) hi'
      have hsj := (flattenTagged_spec 0 fibers).1 (j.val - 2 ^ m) hj'
      rcases hsi.2.2 with ⟨hf1, hp1, ha1, ht1, hss1⟩
      rcases hsj.2.2 with ⟨hf2, hp2, ha2, ht2, hss2⟩
      have ha_eq := hgf_eq_nat _ _ (Prod.mk.inj heq).1
      rw [ha1, ha2] at ha_eq
      have hfeq : ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').1 =
                  ((flattenTagged 0 fibers)[j.val - 2 ^ m]'hj').1 := by
        have := ha_inj hf1 hf2 ha_eq; simpa using this
      have hy_eq := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hteq : ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.2.2.1 =
                  ((flattenTagged 0 fibers)[j.val - 2 ^ m]'hj').2.2.2.1 := by
        rw [ht1, ht2]; simp [hfeq]
      have hs_eq_poly : ptrim (padd (natToPoly ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.2.2.1)
                                    (natToPoly ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.2.2.2)) =
                        ptrim (padd (natToPoly ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.2.2.1)
                                    (natToPoly ((flattenTagged 0 fibers)[j.val - 2 ^ m]'hj').2.2.2.2)) := by
        have hv := congrArg Subtype.val hy_eq
        simp only [F, mkGF2Field, gfOfNat] at hv
        rw [← hteq] at hv; exact hv
      have hs_eq_gf : F.add (gfOfNat m ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.2.2.1 (by rw [ht1]; exact ht_bnd hf1))
                            (gfOfNat m ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.2.2.2 (by rw [hss1]; exact hs_bnd hf1 (List.getElem_mem hp1))) =
                      F.add (gfOfNat m ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.2.2.1 (by rw [ht1]; exact ht_bnd hf1))
                            (gfOfNat m ((flattenTagged 0 fibers)[j.val - 2 ^ m]'hj').2.2.2.2 (by rw [hss2]; exact hs_bnd hf2 (List.getElem_mem hp2))) :=
        Subtype.ext hs_eq_poly
      have hs_eq := hgf_eq_nat _ _ (f_add_cancel_left F hs_eq_gf)
      rw [hss1, hss2] at hs_eq
      have hpeq : ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.1 =
                  ((flattenTagged 0 fibers)[j.val - 2 ^ m]'hj').2.1 := by
        apply Classical.byContradiction
        intro hne
        have hf1' : ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').1 < fibers.length := by simpa using hf1
        have hp1' : ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.1 < (fibers[((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').1]'hf1').2.2.length := by
          simpa using hp1
        have hp2' : ((flattenTagged 0 fibers)[j.val - 2 ^ m]'hj').2.1 < (fibers[((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').1]'hf1').2.2.length := by
          simpa [hfeq] using hp2
        have hs_eq' : (fibers[((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').1]'hf1').2.2[((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.1]'hp1' =
                      (fibers[((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').1]'hf1').2.2[((flattenTagged 0 fibers)[j.val - 2 ^ m]'hj').2.1]'hp2' := by
          simpa [hfeq] using hs_eq
        by_cases hlt : ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.1 < ((flattenTagged 0 fibers)[j.val - 2 ^ m]'hj').2.1
        · exact allFiberDiffs_nonzero hd_pos hf1' hlt hp2' (hs_bnd hf1' (List.getElem_mem hp1')) (hs_bnd hf1' (List.getElem_mem hp2')) hs_eq'
        · exact allFiberDiffs_nonzero hd_pos hf1' (by omega) hp1' (hs_bnd hf1' (List.getElem_mem hp2')) (hs_bnd hf1' (List.getElem_mem hp1')) hs_eq'.symm
      have := (flattenTagged_spec 0 fibers).2 (i.val - 2 ^ m) (j.val - 2 ^ m) hi' hj' hfeq hpeq
      omega
  have hmem : ∀ i : Fin M, if (g i).2.2 then inB ((g i).1, (g i).2.1) else (g i).2.1 = fcube F (g i).1 := by
    intro i; dsimp only [g]
    by_cases hi1 : i.val < 2 ^ m
    · simp only [hi1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    · simp only [hi1, ↓reduceDIte, ↓reduceIte]
      have hi' : i.val - 2 ^ m < (flattenTagged 0 fibers).length := by have := i.isLt; omega
      have hsi := (flattenTagged_spec 0 fibers).1 (i.val - 2 ^ m) hi'
      rcases hsi.2.2 with ⟨hfi, hpi, ha, ht, hs⟩
      refine ⟨((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').1 - 0,
              ((flattenTagged 0 fibers)[i.val - 2 ^ m]'hi').2.1, hfi, hpi,
              ha_bnd hfi, ht_bnd hfi, hs_bnd hfi (List.getElem_mem hpi),
              Subtype.ext (by simp [gfOfNat, ha]),
              Subtype.ext (by simp [F, mkGF2Field, gfOfNat, ht, hs])⟩
  have hdisj : ∀ x y a b ya yb, x ≠ y → inB (a, ya) → inB (b, yb) →
      F.add x y = F.add a b → F.add (fcube F x) (fcube F y) = F.add ya yb → False := by
    intro x y a b ya yb hxy hba hbb h1 h2
    rcases hba with ⟨f1, p1, hf1, hp1, ha1, ht1, hs1, rfl, rfl⟩
    rcases hbb with ⟨f2, p2, hf2, hp2, ha2, ht2, hs2, rfl, rfl⟩
    have hfne : f1 ≠ f2 := by
      intro heq; subst heq
      have : F.add x y = F.zero := by rw [h1, F.add_self]
      exact hxy (f_eq_of_add_eq_zero F this)
    have hL := f_graph_diff_trace F hFm hxy
    rw [h1, h2] at hL
    have hR := hpair_tr hf1 hf2 hfne (List.getElem_mem hp1) (List.getElem_mem hp2) ha1 ha2 ht1 ht2 hs1 hs2
    rw [hR] at hL
    by_cases hm : m % 2 = 0
    · simp [hm] at hL; exact F.one_ne_zero hL
    · simp [hm] at hL; exact F.one_ne_zero hL.symm
  have hBsid : ∀ a1 y1 a2 y2 a3 y3 a4 y4,
      inB (a1, y1) → inB (a2, y2) → inB (a3, y3) → inB (a4, y4) →
      (a1, y1) ≠ (a2, y2) → (a1, y1) ≠ (a3, y3) → (a1, y1) ≠ (a4, y4) →
      (a2, y2) ≠ (a3, y3) → (a2, y2) ≠ (a4, y4) → (a3, y3) ≠ (a4, y4) →
      F.add a1 a2 = F.add a3 a4 → F.add y1 y2 = F.add y3 y4 → False := by
    intro a1 y1 a2 y2 a3 y3 a4 y4 hb1 hb2 hb3 hb4 h12 h13 h14 h23 h24 h34 hsa hsy
    rcases hb1 with ⟨f1, p1, hf1, hp1, ha1, ht1, hs1, rfl, rfl⟩
    rcases hb2 with ⟨f2, p2, hf2, hp2, ha2, ht2, hs2, rfl, rfl⟩
    rcases hb3 with ⟨f3, p3, hf3, hp3, ha3, ht3, hs3, rfl, rfl⟩
    rcases hb4 with ⟨f4, p4, hf4, hp4, ha4, ht4, hs4, rfl, rfl⟩
    have same_diff_cancel : ∀ {fi fj pa pb pc pd : Nat}
        (hfi : fi < fibers.length) (hfj : fj < fibers.length)
        (hpa : pa < (fibers[fi]'hfi).2.2.length) (hpb : pb < (fibers[fi]'hfi).2.2.length)
        (hpc : pc < (fibers[fj]'hfj).2.2.length) (hpd : pd < (fibers[fj]'hfj).2.2.length),
        pa ≠ pb → pc ≠ pd →
        pxorNat m ((fibers[fi]'hfi).2.2[pa]'hpa) ((fibers[fi]'hfi).2.2[pb]'hpb) =
        pxorNat m ((fibers[fj]'hfj).2.2[pc]'hpc) ((fibers[fj]'hfj).2.2[pd]'hpd) →
        fi = fj ∧ ((pa = pc ∧ pb = pd) ∨ (pa = pd ∧ pb = pc)) := by
      intro fi fj pa pb pc pd hfi hfj hpa hpb hpc hpd hab hcd heq
      by_cases h1 : pa < pb <;> by_cases h2 : pc < pd
      · have ⟨hf, hp, hq⟩ := allFiberDiffs_spec hd_nd hfi hfj h1 hpb h2 hpd heq
        exact ⟨hf, Or.inl ⟨hp, hq⟩⟩
      · have heq' := heq.trans (pxorNat_comm m ((fibers[fj]'hfj).2.2[pc]'hpc) ((fibers[fj]'hfj).2.2[pd]'hpd))
        have ⟨hf, hp, hq⟩ := allFiberDiffs_spec hd_nd hfi hfj h1 hpb (by omega) hpc heq'
        exact ⟨hf, Or.inr ⟨hp, hq⟩⟩
      · have heq' := (pxorNat_comm m ((fibers[fi]'hfi).2.2[pb]'hpb) ((fibers[fi]'hfi).2.2[pa]'hpa)).trans heq
        have ⟨hf, hp, hq⟩ := allFiberDiffs_spec hd_nd hfi hfj (by omega) hpa h2 hpd heq'
        exact ⟨hf, Or.inr ⟨hq, hp⟩⟩
      · have heq' := (pxorNat_comm m ((fibers[fi]'hfi).2.2[pb]'hpb) ((fibers[fi]'hfi).2.2[pa]'hpa)).trans
          (heq.trans (pxorNat_comm m ((fibers[fj]'hfj).2.2[pc]'hpc) ((fibers[fj]'hfj).2.2[pd]'hpd)))
        have ⟨hf, hp, hq⟩ := allFiberDiffs_spec hd_nd hfi hfj (by omega) hpa (by omega) hpc heq'
        exact ⟨hf, Or.inl ⟨hq, hp⟩⟩
    have cancel_t : ∀ (t s1 s2 : GF2Elem m), F.add (F.add t s1) (F.add t s2) = F.add s1 s2 := by
      intro t s1 s2
      rw [F.add_assoc t s1, ← F.add_assoc s1 t, F.add_comm s1 t, F.add_assoc t s1,
          ← F.add_assoc t t, F.add_self, f_zero_add]
    have pair_eq_case : ∀ {fa fb pa pb pc pd : Nat}
        (hfa : fa < fibers.length) (hfb : fb < fibers.length)
        (hpa : pa < (fibers[fa]'hfa).2.2.length) (hpb : pb < (fibers[fa]'hfa).2.2.length)
        (hpc : pc < (fibers[fb]'hfb).2.2.length) (hpd : pd < (fibers[fb]'hfb).2.2.length)
        (hta : (fibers[fa]'hfa).2.1 < 2 ^ m) (htb : (fibers[fb]'hfb).2.1 < 2 ^ m)
        (hsa : (fibers[fa]'hfa).2.2[pa]'hpa < 2 ^ m) (hsb : (fibers[fa]'hfa).2.2[pb]'hpb < 2 ^ m)
        (hsc : (fibers[fb]'hfb).2.2[pc]'hpc < 2 ^ m) (hsd : (fibers[fb]'hfb).2.2[pd]'hpd < 2 ^ m),
        pa ≠ pb → pc ≠ pd →
        (fa = fb → pa ≠ pc ∧ pa ≠ pd) →
        F.add (F.add (gfOfNat m _ hta) (gfOfNat m _ hsa)) (F.add (gfOfNat m _ hta) (gfOfNat m _ hsb)) =
        F.add (F.add (gfOfNat m _ htb) (gfOfNat m _ hsc)) (F.add (gfOfNat m _ htb) (gfOfNat m _ hsd)) →
        False := by
      intro fa fb pa pb pc pd hfa hfb hpa hpb hpc hpd hta htb hsa hsb hsc hsd hab hcd hdiff hy
      rw [cancel_t, cancel_t] at hy
      have hpx := hgf_add_pxor hsa hsb hsc hsd hy
      rcases same_diff_cancel hfa hfb hpa hpb hpc hpd hab hcd hpx with ⟨hfeq, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hdiff hfeq).1 rfl
      · exact (hdiff hfeq).2 rfl
    have hpx_a : pxorNat m (pxorNat m (fibers[f1]'hf1).1 (fibers[f2]'hf2).1)
                           (pxorNat m (fibers[f3]'hf3).1 (fibers[f4]'hf4).1) = 0 :=
      (pxorNat_zero_iff (pxorNat_lt ha1 ha2) (pxorNat_lt ha3 ha4)).mpr (hgf_add_pxor ha1 ha2 ha3 ha4 hsa)
    by_cases hf12 : f1 = f2
    · subst hf12
      have hf34 : f3 = f4 := ha_inj hf3 hf4 (hgf_eq_nat ha3 ha4
        (f_eq_of_add_eq_zero F (by rw [← hsa, F.add_self])))
      subst hf34
      exact pair_eq_case hf1 hf3 hp1 hp2 hp3 hp4 ht1 ht3 hs1 hs2 hs3 hs4
        (fun h => h12 (by subst h; rfl)) (fun h => h34 (by subst h; rfl))
        (fun hf => by subst hf; exact ⟨fun h => h13 (by subst h; rfl), fun h => h14 (by subst h; rfl)⟩)
        hsy
    · by_cases hf34 : f3 = f4
      · subst hf34
        have : f1 = f2 := ha_inj hf1 hf2 (hgf_eq_nat ha1 ha2
          (f_eq_of_add_eq_zero F (by rw [hsa, F.add_self])))
        exact hf12 this
      · by_cases hf13 : f1 = f3
        · subst hf13
          have hf24 : f2 = f4 := ha_inj hf2 hf4 (hgf_eq_nat ha2 ha4 (f_add_cancel_left F hsa))
          subst hf24
          exact pair_eq_case hf1 hf2 hp1 hp3 hp2 hp4 ht1 ht2 hs1 hs3 hs2 hs4
            (fun h => h13 (by subst h; rfl)) (fun h => h24 (by subst h; rfl))
            (fun hf => absurd hf hf12) (f_swapEq F hsy)
        · by_cases hf14 : f1 = f4
          · subst hf14
            have hf23 : f2 = f3 := ha_inj hf2 hf3 (hgf_eq_nat ha2 ha3
              (f_add_cancel_left F (by rw [hsa, F.add_comm])))
            subst hf23
            exact pair_eq_case hf1 hf2 hp1 hp4 hp2 hp3 ht1 ht2 hs1 hs4 hs2 hs3
              (fun h => h14 (by subst h; rfl)) (fun h => h23 (by subst h; rfl))
              (fun hf => absurd hf hf12) (f_swapEq F (by rw [hsy, F.add_comm]))
          · by_cases hf23 : f2 = f3
            · subst hf23
              have hf14' : f1 = f4 := ha_inj hf1 hf4 (hgf_eq_nat ha1 ha4
                (f_add_cancel_left F (by rw [F.add_comm (gfOfNat m _ ha2), hsa])))
              exact hf14 hf14'
            · by_cases hf24 : f2 = f4
              · subst hf24
                have hf13' : f1 = f3 := ha_inj hf1 hf3 (hgf_eq_nat ha1 ha3
                  (f_add_cancel_left F (by rw [F.add_comm (gfOfNat m _ ha2), hsa, F.add_comm])))
                exact hf13 hf13'
              · exact hno_quad hf1 hf2 hf3 hf4 hf12 hf13 hf14 hf23 hf24 hf34 hpx_a
  exact ⟨hg_inj, fun i j u v hij hiu hiv hju hjv huv hz =>
    two_slice_sidon F hdisj hBsid (hmem i) (hmem j) (hmem u) (hmem v)
      (hg_inj _ _ hij) (hg_inj _ _ hiu) (hg_inj _ _ hiv)
      (hg_inj _ _ hju) (hg_inj _ _ hjv) (hg_inj _ _ huv) hz⟩

/-! ### Part 5: Subfield basis certificate checker (for concrete Theorem 1 instances) -/

private def bitAt (mask j : Nat) : Bool := (mask / 2 ^ j) % 2 == 1

private theorem bitAt_zero (j : Nat) : bitAt 0 j = false := by
  simp [bitAt]

private theorem bitAt_ext : ∀ (k a b : Nat), a < 2 ^ k → b < 2 ^ k →
    (∀ j, j < k → bitAt a j = bitAt b j) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | k + 1, a, b, ha, hb, hall => by
    have h0 : a % 2 = b % 2 := by
      have := hall 0 (by omega)
      simp only [bitAt, Nat.pow_zero, Nat.div_one] at this
      by_cases h1 : a % 2 = 1 <;> by_cases h2 : b % 2 = 1
      · omega
      · simp [h1, h2] at this
      · simp [h1, h2] at this
      · omega
    have hdiv : a / 2 = b / 2 := by
      apply bitAt_ext k (a / 2) (b / 2)
        (by rw [Nat.pow_succ] at ha; omega)
        (by rw [Nat.pow_succ] at hb; omega)
      intro j hj
      have := hall (j + 1) (by omega)
      simpa [bitAt, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul] using this
    omega

private theorem pcoeff_natToPoly : ∀ (i n : Nat), pcoeff (natToPoly n) i = bitAt n i
  | 0, 0 => by rw [natToPoly_zero]; simp [pcoeff, bitAt]
  | 0, n + 1 => by rw [natToPoly_pos (by omega)]; simp [pcoeff, bitAt]
  | i + 1, 0 => by rw [natToPoly_zero]; simp [pcoeff, bitAt]
  | i + 1, n + 1 => by
    rw [natToPoly_pos (by omega)]
    change pcoeff (natToPoly ((n + 1) / 2)) i = bitAt (n + 1) (i + 1)
    rw [pcoeff_natToPoly i ((n + 1) / 2)]
    simp [bitAt, Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

private def xorFinSum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorFinSum n f) (f n)

private theorem xorFinSum_congr : ∀ {n : Nat} {f g : Nat → Bool},
    (∀ i, i < n → f i = g i) → xorFinSum n f = xorFinSum n g
  | 0, _, _, _ => rfl
  | n + 1, _, _, h => by
    unfold xorFinSum
    rw [xorFinSum_congr (fun i hi => h i (by omega)), h n (by omega)]

private theorem xorFinSum_zero : ∀ {n : Nat} {f : Nat → Bool},
    (∀ i, i < n → f i = false) → xorFinSum n f = false
  | 0, _, _ => rfl
  | n + 1, _, h => by
    unfold xorFinSum
    rw [xorFinSum_zero (fun i hi => h i (by omega)), h n (by omega)]
    rfl

private theorem xorFinSum_xor : ∀ (n : Nat) (f g : Nat → Bool),
    xorFinSum n (fun i => xor (f i) (g i)) = xor (xorFinSum n f) (xorFinSum n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [xorFinSum, xorFinSum_xor n f g]
    cases xorFinSum n f <;> cases xorFinSum n g <;> cases f n <;> cases g n <;> rfl

private theorem xorFinSum_and_left : ∀ (n : Nat) (c : Bool) (f : Nat → Bool),
    xorFinSum n (fun i => c && f i) = (c && xorFinSum n f)
  | 0, c, _ => by cases c <;> rfl
  | n + 1, c, f => by
    simp only [xorFinSum, xorFinSum_and_left n c f]
    cases c <;> cases xorFinSum n f <;> cases f n <;> rfl

private theorem xorFinSum_swap : ∀ (n m : Nat) (f : Nat → Nat → Bool),
    xorFinSum n (fun i => xorFinSum m (fun j => f i j)) =
      xorFinSum m (fun j => xorFinSum n (fun i => f i j))
  | 0, m, f => by
    simp only [xorFinSum]
    exact (xorFinSum_zero (fun _ _ => rfl)).symm
  | n + 1, m, f => by
    simp only [xorFinSum, xorFinSum_swap n m f, xorFinSum_xor]

private theorem xorFinSum_delta : ∀ {k j : Nat} (f : Nat → Bool),
    j < k → xorFinSum k (fun t => f t && decide (j = t)) = f j
  | 0, _, _, hj => by omega
  | k + 1, j, f, hj => by
    unfold xorFinSum
    by_cases hjk : j = k
    · subst hjk
      have hz : xorFinSum j (fun t => f t && decide (j = t)) = false :=
        xorFinSum_zero (fun t ht => by
          have hne : j ≠ t := by omega
          simp [hne])
      rw [hz]; simp
    · have hlt : j < k := by omega
      rw [xorFinSum_delta f hlt]; simp [hjk]

private def linCombAux (basis : List Nat) (mask : Nat) : Nat → Poly
  | 0 => []
  | n + 1 =>
    let rest := linCombAux basis mask n
    if bitAt mask n then padd rest (natToPoly (basis.getD n 0)) else rest

private def linCombPoly (basis : List Nat) (mask : Nat) : Poly :=
  ptrim (linCombAux basis mask basis.length)

private theorem linCombAux_zero (basis : List Nat) : ∀ n, linCombAux basis 0 n = []
  | 0 => rfl
  | n + 1 => by simp [linCombAux, bitAt_zero, linCombAux_zero basis n]

private theorem linCombPoly_zero (basis : List Nat) : linCombPoly basis 0 = [] := by
  simp [linCombPoly, linCombAux_zero, ptrim]

private theorem pcoeff_linCombAux (basis : List Nat) (mask r : Nat) :
    ∀ n, pcoeff (linCombAux basis mask n) r =
      xorFinSum n (fun t => bitAt mask t && bitAt (basis.getD t 0) r)
  | 0 => rfl
  | n + 1 => by
    simp only [linCombAux, xorFinSum]
    cases hb : bitAt mask n
    · simp [pcoeff_linCombAux basis mask r n]
    · simp [pcoeff_padd, pcoeff_linCombAux basis mask r n, pcoeff_natToPoly]

private theorem pcoeff_linCombPoly (basis : List Nat) (mask r : Nat) :
    pcoeff (linCombPoly basis mask) r =
      xorFinSum basis.length (fun t => bitAt mask t && bitAt (basis.getD t 0) r) := by
  rw [linCombPoly, pcoeff_ptrim, pcoeff_linCombAux]

private theorem linCombAux_deg_le {m : Nat} {basis : List Nat}
    (hb : ∀ b ∈ basis, b < 2 ^ m) (mask : Nat) :
    ∀ n, n ≤ basis.length → pdeg (linCombAux basis mask n) ≤ m
  | 0, _ => by simp [linCombAux, pdeg, ptrim]
  | n + 1, hn => by
    simp only [linCombAux]
    have ih := linCombAux_deg_le hb mask n (by omega)
    split
    · have hlt : n < basis.length := by omega
      have hget : basis.getD n 0 = basis[n]'hlt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rw [hget]
      have hbl : pdeg (natToPoly (basis[n]'hlt)) ≤ m := by
        simp only [pdeg, natToPoly_trim]
        exact natToPoly_len_le m _ (hb _ (List.getElem_mem hlt))
      have := pdeg_padd_le (linCombAux basis mask n) (natToPoly (basis[n]'hlt))
      omega
    · exact ih

private theorem linCombPoly_len_le {m : Nat} {basis : List Nat}
    (hb : ∀ b ∈ basis, b < 2 ^ m) (mask : Nat) :
    (linCombPoly basis mask).length ≤ m := by
  have h := linCombAux_deg_le hb mask basis.length (Nat.le_refl _)
  simpa [linCombPoly, pdeg, ptrim_idemp] using h

private theorem linCombPoly_frob {k m : Nat} {p : Poly} (hirr : isIrredBool p m = true)
    {basis : List Nat}
    (hb : ∀ b ∈ basis, b < 2 ^ m)
    (hf : ∀ b ∈ basis, pfFrob p k (natToPoly b) = natToPoly b)
    (mask : Nat) :
    ∀ n (hn : n ≤ basis.length),
      frob (mkGF2Field m p hirr) k
        ⟨ptrim (linCombAux basis mask n), ptrim_idemp _,
          by simpa [pdeg, ptrim_idemp] using linCombAux_deg_le hb mask n hn⟩ =
        ⟨ptrim (linCombAux basis mask n), ptrim_idemp _,
          by simpa [pdeg, ptrim_idemp] using linCombAux_deg_le hb mask n hn⟩
  | 0, _ => f_frob_zero (mkGF2Field m p hirr) k
  | n + 1, hn => by
    let F := mkGF2Field m p hirr
    have ih := linCombPoly_frob hirr hb hf mask n (by omega)
    let prev : GF2Elem m := ⟨ptrim (linCombAux basis mask n), ptrim_idemp _,
      by simpa [pdeg, ptrim_idemp] using linCombAux_deg_le hb mask n (by omega)⟩
    cases hbit : bitAt mask n
    · have heq : (⟨ptrim (linCombAux basis mask (n + 1)), ptrim_idemp _,
          by simpa [pdeg, ptrim_idemp] using linCombAux_deg_le hb mask (n + 1) hn⟩ : GF2Elem m) = prev :=
        Subtype.ext (by simp [linCombAux, hbit, prev])
      rw [heq]; exact ih
    · have hlt : n < basis.length := by omega
      have hget : basis.getD n 0 = basis[n]'hlt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      let be : GF2Elem m := gfOfNat m (basis[n]'hlt) (hb _ (List.getElem_mem hlt))
      have hbe : frob F k be = be :=
        Subtype.ext ((pfFrob_val hirr k be).trans (hf _ (List.getElem_mem hlt)))
      have heq : (⟨ptrim (linCombAux basis mask (n + 1)), ptrim_idemp _,
          by simpa [pdeg, ptrim_idemp] using linCombAux_deg_le hb mask (n + 1) hn⟩ : GF2Elem m) =
          F.add prev be := by
        apply gf2Elem_ext
        intro i
        simp only [linCombAux, hbit, ↓reduceIte, hget, F, mkGF2Field, prev, be, gfOfNat,
                   pcoeff_ptrim, pcoeff_padd]
      rw [heq]
      change frob F k (F.add prev be) = F.add prev be
      rw [f_frob_add F k prev be, ih, hbe]

private def checkLeftInvMat (k : Nat) (basis pivRows pivInv : List Nat) : Bool :=
  (basis.length == k) && (pivRows.length == k) && (pivInv.length == k) &&
  allFrom (fun j =>
    allFrom (fun t =>
      xorFinSum k (fun r => bitAt (pivInv.getD r 0) j && bitAt (basis.getD t 0) (pivRows.getD r 0))
        == decide (j = t))
      0 k)
    0 k

private theorem checkLeftInvMat_inj {k : Nat} {basis pivRows pivInv : List Nat}
    (hmat : checkLeftInvMat k basis pivRows pivInv = true)
    {a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (heq : linCombPoly basis a = linCombPoly basis b) : a = b := by
  simp only [checkLeftInvMat, Bool.and_eq_true, beq_iff_eq] at hmat
  rcases hmat with ⟨⟨⟨hbl, _⟩, _⟩, hall⟩
  apply bitAt_ext k a b ha hb
  intro j hj
  have extract : ∀ x : Nat,
      xorFinSum k (fun r => bitAt (pivInv.getD r 0) j && pcoeff (linCombPoly basis x) (pivRows.getD r 0)) =
      bitAt x j := by
    intro x
    have h1 : xorFinSum k (fun r => bitAt (pivInv.getD r 0) j && pcoeff (linCombPoly basis x) (pivRows.getD r 0)) =
        xorFinSum k (fun r => xorFinSum k (fun t =>
          bitAt (pivInv.getD r 0) j && (bitAt x t && bitAt (basis.getD t 0) (pivRows.getD r 0)))) := by
      apply xorFinSum_congr; intro r _
      rw [pcoeff_linCombPoly, hbl, ← xorFinSum_and_left]
    rw [h1, xorFinSum_swap]
    have h2 : xorFinSum k (fun t => xorFinSum k (fun r =>
          bitAt (pivInv.getD r 0) j && (bitAt x t && bitAt (basis.getD t 0) (pivRows.getD r 0)))) =
        xorFinSum k (fun t => bitAt x t && decide (j = t)) := by
      apply xorFinSum_congr; intro t ht
      have hcomm : xorFinSum k (fun r =>
            bitAt (pivInv.getD r 0) j && (bitAt x t && bitAt (basis.getD t 0) (pivRows.getD r 0))) =
          xorFinSum k (fun r =>
            bitAt x t && (bitAt (pivInv.getD r 0) j && bitAt (basis.getD t 0) (pivRows.getD r 0))) := by
        apply xorFinSum_congr; intro r _
        cases bitAt (pivInv.getD r 0) j <;> cases bitAt x t <;>
          cases bitAt (basis.getD t 0) (pivRows.getD r 0) <;> rfl
      rw [hcomm, xorFinSum_and_left]
      have hrow := allFrom_spec hall (d := j) (by omega) (by omega)
      have hent := allFrom_spec hrow (d := t) (by omega) (by omega)
      simp only [beq_iff_eq] at hent
      rw [hent]
    rw [h2, xorFinSum_delta (fun t => bitAt x t) hj]
  rw [← extract a, ← extract b, heq]

private def checkSubfieldCert (k polyNat gamma : Nat) (basis pivRows pivInv : List Nat) : Bool :=
  let m := 2 * k
  let p := natToPolyBits (m + 1) polyNat
  let lim := 2 ^ m
  (k % 2 == 1) &&
  (polyNat < 2 ^ (m + 1)) &&
  isIrredBool p m &&
  (pfFrob p m [false, true] == [false, true]) &&
  (gamma < lim) &&
  (pfAdd (natToPolyBits m gamma) (pfFrob p k (natToPolyBits m gamma)) == [true]) &&
  basis.all (fun b => (b < lim) && (pfFrob p k (natToPolyBits m b) == natToPolyBits m b)) &&
  checkLeftInvMat k basis pivRows pivInv

private def subfieldMap (k polyNat gamma : Nat) (basis : List Nat)
    (hirr : isIrredBool (natToPoly polyNat) (2 * k) = true)
    (hgam : gamma < 2 ^ (2 * k))
    (hbb : ∀ b ∈ basis, b < 2 ^ (2 * k))
    (M : Nat) (hM : M = 2 ^ (2 * k) + 2 ^ (k + 1) - 1) :
    Fin M → (Fin (4 * k + 1) → Bool) :=
  let m := 2 * k
  let p := natToPoly polyNat
  let F := mkGF2Field m p hirr
  let γ := gfOfNat m gamma hgam
  let eK : Fin (2 ^ k) → GF2Elem m := fun j =>
    ⟨linCombPoly basis j.val, ptrim_idemp _, linCombPoly_len_le hbb j.val⟩
  fun i r =>
    let pt : GF2Elem m × GF2Elem m × Bool :=
      if h1 : i.val < 2 ^ (2 * k) then
        let x := gfOfNat m i.val h1
        (x, fcube F x, false)
      else if h2 : i.val < 2 ^ (2 * k) + 2 ^ k then
        let a := eK ⟨i.val - 2 ^ (2 * k), by omega⟩
        (a, F.mul γ (fcube F a), true)
      else
        let a := eK ⟨i.val - (2 ^ (2 * k) + 2 ^ k) + 1, by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          have := i.isLt; omega⟩
        (a, F.add (F.mul γ (fcube F a)) a, true)
    encodePt m pt ⟨r.val, by have := r.isLt; omega⟩

private theorem subfieldCert_sound {k polyNat gamma M : Nat}
    {basis pivRows pivInv : List Nat}
    (hchk : checkSubfieldCert k polyNat gamma basis pivRows pivInv = true)
    (hM : M = 2 ^ (2 * k) + 2 ^ (k + 1) - 1) :
    ∃ (hirr : isIrredBool (natToPoly polyNat) (2 * k) = true)
      (hgam : gamma < 2 ^ (2 * k))
      (hbb : ∀ b ∈ basis, b < 2 ^ (2 * k)),
      ValidSidonSet (4 * k + 1) M (subfieldMap k polyNat gamma basis hirr hgam hbb M hM) := by
  simp only [checkSubfieldCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hk, hplt⟩, hirr0⟩, hgen0⟩, hgam⟩, hrelγ0⟩, hball⟩, hmat⟩
  have hpeq : natToPolyBits (2 * k + 1) polyNat = natToPoly polyNat := natToPolyBits_eq _ _ hplt
  have hgeq : natToPolyBits (2 * k) gamma = natToPoly gamma := natToPolyBits_eq _ _ hgam
  have hirr : isIrredBool (natToPoly polyNat) (2 * k) = true := by rw [← hpeq]; exact hirr0
  have hgen : pfFrob (natToPoly polyNat) (2 * k) [false, true] = [false, true] := by rw [← hpeq]; exact hgen0
  have hrelγ : pfAdd (natToPoly gamma) (pfFrob (natToPoly polyNat) k (natToPoly gamma)) = [true] := by
    rw [← hpeq, ← hgeq]; exact hrelγ0
  have hball' := List.all_eq_true.mp hball
  have hbb : ∀ b ∈ basis, b < 2 ^ (2 * k) := fun b hb => by
    have := hball' b hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
  have hbf : ∀ b ∈ basis, pfFrob (natToPoly polyNat) k (natToPoly b) = natToPoly b := fun b hb => by
    have := hball' b hb; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rw [← hpeq, ← natToPolyBits_eq (2 * k) b this.1]; exact this.2
  refine ⟨hirr, hgam, hbb, ?_⟩
  let m := 2 * k
  let p := natToPoly polyNat
  let F := mkGF2Field m p hirr
  let γ := gfOfNat m gamma hgam
  have hm2 : m ≥ 2 := by omega
  have hF2k : ∀ z : GF2Elem m, frob F (2 * k) z = z := frob_all_of_gen hirr hm2 hgen
  have hγ : frelTrace F k γ = F.one := by
    apply Subtype.ext
    change pfAdd (natToPoly gamma) (frob F k γ).1 = [true]
    rw [pfFrob_val hirr k γ]
    exact hrelγ
  let eL : Fin (2 ^ (2 * k)) → GF2Elem m := fun i => gfOfNat m i.val i.isLt
  have heL : ∀ i j, eL i = eL j → i = j := fun _ _ h => gfOfNat_inj m h
  let eK : Fin (2 ^ k) → GF2Elem m := fun j =>
    ⟨linCombPoly basis j.val, ptrim_idemp _, linCombPoly_len_le hbb j.val⟩
  have heK_inj : ∀ i j, eK i = eK j → i = j := fun i j h =>
    Fin.ext (checkLeftInvMat_inj hmat i.isLt j.isLt (congrArg Subtype.val h))
  have heK_sub : ∀ i, frob F k (eK i) = eK i := fun i =>
    linCombPoly_frob hirr hbb hbf i.val basis.length (Nat.le_refl _)
  have heK_zero : eK ⟨0, Nat.two_pow_pos k⟩ = F.zero :=
    Subtype.ext (linCombPoly_zero basis)
  have hfs := subfield_gold_of_gamma F hk γ hγ hF2k eL heL eK heK_inj heK_sub heK_zero
  dsimp only at hfs
  have hvs := validSidon_of_field hirr hfs
  subst hM
  have hcast : ∀ (u v : Fin (2 * m + 1) → Bool),
      (fun r : Fin (4 * k + 1) => u ⟨r.val, by have := r.isLt; omega⟩) =
      (fun r : Fin (4 * k + 1) => v ⟨r.val, by have := r.isLt; omega⟩) → u = v := by
    intro u v h; funext r
    exact congrFun h ⟨r.val, by have := r.isLt; omega⟩
  refine ⟨fun i j hij heq => hvs.1 i j hij (hcast _ _ heq),
          fun i j u v hij hiu hiv hju hjv huv hz =>
            hvs.2 i j u v hij hiu hiv hju hjv huv (hcast _ _ hz)⟩

/-! ### Part 6: Exact `[N, N - n, 5]_2` linear code lifting & `O(n^2)` certificate checker -/

private def rawColPoly (m : Nat) (p : Poly) (b0a b0y i : Nat) : Poly × Poly × Bool :=
  let idx := i + 1
  if idx < 2 ^ m then
    let x := natToPolyBits m idx
    (x, pfCube p x, false)
  else
    (natToPolyBits m b0a, natToPolyBits m b0y, true)

private def rawColVec (m : Nat) (c : Poly × Poly × Bool) : Fin (2 * m + 1) → Bool :=
  fun r =>
    if r.val < m then pcoeff c.1 r.val
    else if r.val < 2 * m then pcoeff c.2.1 (r.val - m)
    else c.2.2

private def sumSelectedCols (cols : List (Poly × Poly × Bool)) (mask : Nat) : Poly × Poly × Bool :=
  let rec go (j : Nat) : List (Poly × Poly × Bool) → Poly × Poly × Bool
    | [] => ([], [], false)
    | c :: cs =>
      let rest := go (j + 1) cs
      if bitAt mask j then (padd c.1 rest.1, padd c.2.1 rest.2.1, xor c.2.2 rest.2.2) else rest
  go 0 cols

private def selectFinCols {N : Nat} (mask : Nat) : Nat → List Nat → List (Fin N)
  | _, [] => []
  | j, idx :: rest =>
    let tail := selectFinCols mask (j + 1) rest
    if h : bitAt mask j ∧ idx < N then ⟨idx, h.2⟩ :: tail else tail

private def checkCodeCert (m polyNat b0a b0y : Nat) (pivIdx pivInv w5Idx : List Nat) : Bool :=
  let n := 2 * m + 1
  let p := natToPolyBits (m + 1) polyNat
  let cols := pivIdx.map (rawColPoly m p b0a b0y)
  (polyNat < 2 ^ (m + 1)) &&
  (b0a < 2 ^ m) &&
  (b0y < 2 ^ m) &&
  (pivIdx.length == n) &&
  (pivInv.length == n) &&
  pivIdx.all (fun i => i < 2 ^ m) &&
  allFrom (fun r =>
    let s := sumSelectedCols cols (pivInv.getD r 0)
    allFrom (fun row =>
      let bit :=
        if row < m then pcoeff s.1 row
        else if row < 2 * m then pcoeff s.2.1 (row - m)
        else s.2.2
      bit == decide (row = r))
      0 n)
    0 n &&
  match w5Idx with
  | [i1, i2, i3, i4, i5] =>
    (i1 < i2) && (i2 < i3) && (i3 < i4) && (i4 < i5) && (i5 < 2 ^ m) &&
    let c1 := rawColPoly m p b0a b0y i1
    let c2 := rawColPoly m p b0a b0y i2
    let c3 := rawColPoly m p b0a b0y i3
    let c4 := rawColPoly m p b0a b0y i4
    let c5 := rawColPoly m p b0a b0y i5
    let sx := padd c1.1 (padd c2.1 (padd c3.1 (padd c4.1 c5.1)))
    let sy := padd c1.2.1 (padd c2.2.1 (padd c3.2.1 (padd c4.2.1 c5.2.1)))
    let sb := xor c1.2.2 (xor c2.2.2 (xor c3.2.2 (xor c4.2.2 c5.2.2)))
    (ptrim sx).isEmpty && (ptrim sy).isEmpty && (!sb)
  | _ => false

private theorem selectFinCols_sum {m N : Nat} {p : Poly} {b0a b0y : Nat}
    {H : Fin N → (Fin (2 * m + 1) → Bool)}
    (hagree : ∀ (i : Nat) (_hi : i < 2 ^ m) (hiN : i < N),
      H ⟨i, hiN⟩ = rawColVec m (rawColPoly m p b0a b0y i))
    (mask : Nat) :
    ∀ (j : Nat) (idxs : List Nat),
      (∀ i ∈ idxs, i < 2 ^ m ∧ i < N) →
      vecSumList ((selectFinCols (N := N) mask j idxs).map H) =
        rawColVec m (sumSelectedCols.go mask j (idxs.map (rawColPoly m p b0a b0y)))
  | _, [], _ => by
    funext r; simp only [selectFinCols, List.map_nil, vecSumList, sumSelectedCols.go, rawColVec, vecZero]
    split
    · rfl
    · split <;> rfl
  | j, idx :: rest, hall => by
    have ⟨hi1, hi2⟩ := hall idx (List.mem_cons_self ..)
    have ih := selectFinCols_sum hagree mask (j + 1) rest (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [selectFinCols, List.map_cons, sumSelectedCols.go]
    by_cases hb : bitAt mask j = true
    · simp only [hb, hi2, and_self, ↓reduceDIte, ↓reduceIte, List.map_cons, vecSumList]
      rw [ih, hagree idx hi1 hi2]
      funext r
      simp only [vecAdd, rawColVec]
      split
      · exact (pcoeff_padd _ _ _).symm
      · split
        · exact (pcoeff_padd _ _ _).symm
        · rfl
    · have hbf : bitAt mask j = false := by cases h : bitAt mask j <;> simp_all
      simp only [hbf, Bool.false_eq_true, false_and, ↓reduceDIte, ↓reduceIte]
      exact ih

private theorem validLinearCode5_of_cert {m N polyNat b0a b0y : Nat}
    {pivIdx pivInv w5Idx : List Nat}
    {f : Fin (N + 1) → (Fin (2 * m + 1) → Bool)}
    (hv : ValidSidonSet (2 * m + 1) (N + 1) f)
    (hf0 : f ⟨0, Nat.succ_pos N⟩ = vecZero (2 * m + 1))
    (hN : 2 ^ m ≤ N)
    (hagree : polyNat < 2 ^ (m + 1) → b0a < 2 ^ m → b0y < 2 ^ m →
      ∀ (i : Nat) (_hi : i < 2 ^ m) (hiN : i < N),
        f ⟨i + 1, by omega⟩ = rawColVec m (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i))
    (hcode : checkCodeCert m polyNat b0a b0y pivIdx pivInv w5Idx = true) :
    ValidLinearCode5 (2 * m + 1) N (fun i => f i.succ) := by
  let H : Fin N → (Fin (2 * m + 1) → Bool) := fun i => f i.succ
  have vecAdd_eq_zero_iff : ∀ u v : Fin (2 * m + 1) → Bool,
      vecAdd u v = vecZero (2 * m + 1) → u = v := by
    intro u v h; funext r
    have hr := congrFun h r; simp only [vecAdd, vecZero] at hr
    cases hu : u r <;> cases hv' : v r <;> simp [hu, hv'] at hr ⊢
  have hd1 : ∀ i : Fin N, H i ≠ vecZero (2 * m + 1) := by
    intro i hz; rw [← hf0] at hz
    exact hv.1 i.succ ⟨0, Nat.succ_pos N⟩ (fun h => by have := congrArg Fin.val h; simp [Fin.succ] at this) hz
  have hd2 : ∀ i j : Fin N, i ≠ j → vecAdd (H i) (H j) ≠ vecZero (2 * m + 1) := by
    intro i j hij hz
    exact hv.1 i.succ j.succ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; exact this)))
      (vecAdd_eq_zero_iff _ _ hz)
  have hd3 : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      vecAdd (vecAdd (H i) (H j)) (H k) ≠ vecZero (2 * m + 1) := by
    intro i j k hij hik hjk hz
    have h4 : vecAdd (vecAdd (f i.succ) (f j.succ)) (vecAdd (f k.succ) (f ⟨0, Nat.succ_pos N⟩)) =
        vecZero (2 * m + 1) := by
      rw [hf0]
      have hzk : vecAdd (f k.succ) (vecZero (2 * m + 1)) = f k.succ := by
        funext r; simp [vecAdd, vecZero]
      rw [hzk]; exact hz
    have hne : ∀ a b : Fin N, a ≠ b → a.succ ≠ b.succ := fun a b hab h =>
      hab (Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; exact this))
    have hnz : ∀ a : Fin N, a.succ ≠ ⟨0, Nat.succ_pos N⟩ := fun a h => by
      have := congrArg Fin.val h; simp [Fin.succ] at this
    exact hv.2 i.succ j.succ k.succ ⟨0, Nat.succ_pos N⟩
      (hne i j hij) (hne i k hik) (hnz i) (hne j k hjk) (hnz j) (hnz k) h4
  have hd4 : ∀ i j k l : Fin N, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      vecAdd (vecAdd (H i) (H j)) (vecAdd (H k) (H l)) ≠ vecZero (2 * m + 1) := by
    intro i j k l hij hik hil hjk hjl hkl
    have hne : ∀ a b : Fin N, a ≠ b → a.succ ≠ b.succ := fun a b hab h =>
      hab (Fin.ext (by have := congrArg Fin.val h; simp [Fin.succ] at this; exact this))
    exact hv.2 i.succ j.succ k.succ l.succ
      (hne i j hij) (hne i k hik) (hne i l hil) (hne j k hjk) (hne j l hjl) (hne k l hkl)
  simp only [checkCodeCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcode
  rcases hcode with ⟨⟨⟨⟨⟨⟨⟨hplt, hba⟩, hby⟩, _⟩, _⟩, hpiv_lt⟩, hspan_chk⟩, hw5_chk⟩
  have hagr := hagree hplt hba hby
  have hspan : ∀ r : Fin (2 * m + 1), ∃ cols : List (Fin N),
      vecSumList (cols.map H) = stdBasis (2 * m + 1) r := by
    intro r
    refine ⟨selectFinCols (pivInv.getD r.val 0) 0 pivIdx, ?_⟩
    have hbound : ∀ i ∈ pivIdx, i < 2 ^ m ∧ i < N := fun i hi => by
      have hlt : i < 2 ^ m := of_decide_eq_true (List.all_eq_true.mp hpiv_lt i hi)
      exact ⟨hlt, by omega⟩
    rw [selectFinCols_sum (H := H) (fun i hi hiN => hagr i hi hiN) _ 0 pivIdx hbound]
    funext row
    have hr := allFrom_spec hspan_chk (d := r.val) (by omega) (by have := r.isLt; omega)
    have hrow := allFrom_spec hr (d := row.val) (by omega) (by have := row.isLt; omega)
    simp only [beq_iff_eq, sumSelectedCols] at hrow
    change (if row.val < m then pcoeff (sumSelectedCols.go (pivInv.getD r.val 0) 0 (pivIdx.map (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y))).1 row.val
            else if row.val < 2 * m then pcoeff (sumSelectedCols.go (pivInv.getD r.val 0) 0 (pivIdx.map (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y))).2.1 (row.val - m)
            else (sumSelectedCols.go (pivInv.getD r.val 0) 0 (pivIdx.map (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y))).2.2) = decide (row = r)
    rw [hrow]
    by_cases h : row = r
    · subst h; simp
    · have hvne : row.val ≠ r.val := fun he => h (Fin.ext he)
      simp [h, hvne]
  have hw5 : ∃ i₁ i₂ i₃ i₄ i₅ : Fin N,
      i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₁ ≠ i₅ ∧
      i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₂ ≠ i₅ ∧
      i₃ ≠ i₄ ∧ i₃ ≠ i₅ ∧ i₄ ≠ i₅ ∧
      vecSumList [H i₁, H i₂, H i₃, H i₄, H i₅] = vecZero (2 * m + 1) := by
    cases w5Idx with
    | nil => cases hw5_chk
    | cons i1 r1 =>
      cases r1 with
      | nil => cases hw5_chk
      | cons i2 r2 =>
        cases r2 with
        | nil => cases hw5_chk
        | cons i3 r3 =>
          cases r3 with
          | nil => cases hw5_chk
          | cons i4 r4 =>
            cases r4 with
            | nil => cases hw5_chk
            | cons i5 r5 =>
              cases r5 with
              | cons _ _ => cases hw5_chk
              | nil =>
                simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hw5_chk
                rcases hw5_chk with ⟨⟨⟨⟨⟨h12, h23⟩, h34⟩, h45⟩, h5lt⟩, ⟨hsx0, hsy0⟩, hsb⟩
                have hsx := list_isEmpty_iff.mp hsx0
                have hsy := list_isEmpty_iff.mp hsy0
                refine ⟨⟨i1, by omega⟩, ⟨i2, by omega⟩, ⟨i3, by omega⟩, ⟨i4, by omega⟩, ⟨i5, by omega⟩,
                  by intro h; have := congrArg Fin.val h; simp at this; omega,
                  by intro h; have := congrArg Fin.val h; simp at this; omega,
                  by intro h; have := congrArg Fin.val h; simp at this; omega,
                  by intro h; have := congrArg Fin.val h; simp at this; omega,
                  by intro h; have := congrArg Fin.val h; simp at this; omega,
                  by intro h; have := congrArg Fin.val h; simp at this; omega,
                  by intro h; have := congrArg Fin.val h; simp at this; omega,
                  by intro h; have := congrArg Fin.val h; simp at this; omega,
                  by intro h; have := congrArg Fin.val h; simp at this; omega,
                  by intro h; have := congrArg Fin.val h; simp at this; omega,
                  ?_⟩
                simp only [vecSumList, H, Fin.succ]
                rw [hagr i1 (by omega) (by omega), hagr i2 (by omega) (by omega),
                    hagr i3 (by omega) (by omega), hagr i4 (by omega) (by omega),
                    hagr i5 (by omega) (by omega)]
                funext row
                simp only [vecAdd, rawColVec, vecZero, Bool.xor_false]
                split
                · have : pcoeff (padd (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i1).1
                          (padd (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i2).1
                          (padd (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i3).1
                          (padd (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i4).1
                                (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i5).1)))) row.val = false := by
                    rw [← pcoeff_ptrim, hsx]; rfl
                  simpa only [pcoeff_padd] using this
                · split
                  · have : pcoeff (padd (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i1).2.1
                            (padd (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i2).2.1
                            (padd (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i3).2.1
                            (padd (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i4).2.1
                                  (rawColPoly m (natToPolyBits (m + 1) polyNat) b0a b0y i5).2.1)))) (row.val - m) = false := by
                      rw [← pcoeff_ptrim, hsy]; rfl
                    simpa only [pcoeff_padd] using this
                  · exact hsb
  exact ⟨hd1, hd2, hd3, hd4, hspan, hw5⟩

private theorem multiFiber_code_sound {m polyNat N b0a b0y : Nat} {tb : List Bool}
    {fibers : List (Nat × Nat × List Nat)} {invs : List (Nat × Nat × Nat)}
    {pivIdx pivInv w5Idx : List Nat}
    (hchk : checkMultiFiber m polyNat tb fibers invs = true)
    (hM : N + 1 = 2 ^ m + (flattenTagged 0 fibers).length)
    (hf0eq : (flattenTagged 0 fibers).head? = some (0, 0, b0a, b0y, 0))
    (hN : 2 ^ m ≤ N)
    (hcode : checkCodeCert m polyNat b0a b0y pivIdx pivInv w5Idx = true) :
    ∃ H : Fin N → (Fin (2 * m + 1) → Bool), ValidLinearCode5 (2 * m + 1) N H := by
  rcases multiFiber_sound hchk hM with ⟨hirr, hbnd, hv⟩
  refine ⟨fun i => multiFiberMap m polyNat fibers hirr hbnd (N + 1) hM i.succ,
          validLinearCode5_of_cert hv ?_ hN ?_ hcode⟩
  · funext r
    have h0 : 0 < 2 ^ m := Nat.two_pow_pos m
    simp only [multiFiberMap, h0, ↓reduceDIte, encodePt, vecZero]
    have hgf0 : gfOfNat m 0 h0 = (mkGF2Field m (natToPoly polyNat) hirr).zero :=
      Subtype.ext natToPoly_zero
    rw [hgf0]
    have hcube0 : fcube (mkGF2Field m (natToPoly polyNat) hirr)
        (mkGF2Field m (natToPoly polyNat) hirr).zero =
        (mkGF2Field m (natToPoly polyNat) hirr).zero := by
      simp only [fcube, f_mul_zero]
    rw [hcube0]
    split
    · rfl
    · split <;> rfl
  · intro hplt hba hby i hi hiN
    have hpeq : natToPolyBits (m + 1) polyNat = natToPoly polyNat := natToPolyBits_eq _ _ hplt
    funext r
    simp only [multiFiberMap, rawColPoly, rawColVec, hpeq]
    by_cases hlt : i + 1 < 2 ^ m
    · have hxeq : natToPolyBits m (i + 1) = natToPoly (i + 1) := natToPolyBits_eq _ _ hlt
      simp only [hlt, ↓reduceDIte, ↓reduceIte, hxeq, encodePt]
      rfl
    · have hsub : i + 1 - 2 ^ m = 0 := by omega
      have hlen_pos : 0 < (flattenTagged 0 fibers).length := by omega
      have hflat0 : (flattenTagged 0 fibers)[0]'hlen_pos = (0, 0, b0a, b0y, 0) := by
        have haux : ∀ (l : List (Nat × Nat × Nat × Nat × Nat)) (hp : 0 < l.length),
            l.head? = some (0, 0, b0a, b0y, 0) → l[0]'hp = (0, 0, b0a, b0y, 0) := by
          intro l hp hh
          cases l with
          | nil => simp at hp
          | cons e es => simp at hh; exact hh
        exact haux _ hlen_pos hf0eq
      have hadd0 : ptrim (padd (natToPoly b0y) (natToPoly 0)) = natToPoly b0y := by
        rw [natToPoly_zero, ptrim_eq_of_peq (padd_nil_right _), natToPoly_trim]
      have hba_eq : natToPolyBits m b0a = natToPoly b0a := natToPolyBits_eq _ _ hba
      have hby_eq : natToPolyBits m b0y = natToPoly b0y := natToPolyBits_eq _ _ hby
      simp only [hlt, ↓reduceDIte, ↓reduceIte, hba_eq, hby_eq, encodePt]
      have hidx_eq : (flattenTagged 0 fibers)[i + 1 - 2 ^ m]'(by omega) = (0, 0, b0a, b0y, 0) := by
        simpa [hsub] using hflat0
      simp only [hidx_eq, gfOfNat, mkGF2Field, hadd0]

private theorem subfield_code_sound {k polyNat gamma N : Nat}
    {basis pivRows pivInv pivIdx pivInvC w5Idx : List Nat}
    (hchk : checkSubfieldCert k polyNat gamma basis pivRows pivInv = true)
    (hM : N + 1 = 2 ^ (2 * k) + 2 ^ (k + 1) - 1)
    (hN : 2 ^ (2 * k) ≤ N)
    (hcode : checkCodeCert (2 * k) polyNat 0 0 pivIdx pivInvC w5Idx = true) :
    ∃ H : Fin N → (Fin (4 * k + 1) → Bool), ValidLinearCode5 (4 * k + 1) N H := by
  rcases subfieldCert_sound hchk hM with ⟨hirr, hgam, hbb, hv⟩
  let fRaw : Fin (N + 1) → (Fin (2 * (2 * k) + 1) → Bool) := fun i r =>
    subfieldMap k polyNat gamma basis hirr hgam hbb (N + 1) hM i ⟨r.val, by have := r.isLt; omega⟩
  have hcast_eq : ∀ u v : Fin (4 * k + 1) → Bool,
      (fun r : Fin (2 * (2 * k) + 1) => u ⟨r.val, by have := r.isLt; omega⟩) =
      (fun r : Fin (2 * (2 * k) + 1) => v ⟨r.val, by have := r.isLt; omega⟩) → u = v := by
    intro u v h; funext r; exact congrFun h ⟨r.val, by have := r.isLt; omega⟩
  have hvRaw : ValidSidonSet (2 * (2 * k) + 1) (N + 1) fRaw :=
    ⟨fun i j hij heq => hv.1 i j hij (hcast_eq _ _ heq),
     fun i j u v hij hiu hiv hju hjv huv hz =>
       hv.2 i j u v hij hiu hiv hju hjv huv (hcast_eq _ _ hz)⟩
  have hlc := validLinearCode5_of_cert (m := 2 * k) (polyNat := polyNat) (b0a := 0) (b0y := 0)
    hvRaw
    (by
      funext r
      have h0 : 0 < 2 ^ (2 * k) := Nat.two_pow_pos (2 * k)
      simp only [fRaw, subfieldMap, h0, ↓reduceDIte, encodePt, vecZero]
      have hgf0 : gfOfNat (2 * k) 0 h0 = (mkGF2Field (2 * k) (natToPoly polyNat) hirr).zero :=
        Subtype.ext natToPoly_zero
      rw [hgf0]
      have hcube0 : fcube (mkGF2Field (2 * k) (natToPoly polyNat) hirr)
          (mkGF2Field (2 * k) (natToPoly polyNat) hirr).zero =
          (mkGF2Field (2 * k) (natToPoly polyNat) hirr).zero := by
        simp only [fcube, f_mul_zero]
      rw [hcube0]
      split
      · rfl
      · split <;> rfl)
    hN
    (by
      intro hplt _ _ i hi hiN
      have hpeq : natToPolyBits (2 * k + 1) polyNat = natToPoly polyNat := natToPolyBits_eq _ _ hplt
      funext r
      by_cases hlt : i + 1 < 2 ^ (2 * k)
      · have hxeq : natToPolyBits (2 * k) (i + 1) = natToPoly (i + 1) := natToPolyBits_eq _ _ hlt
        simp only [fRaw, subfieldMap, hlt, ↓reduceDIte, rawColPoly, rawColVec, ↓reduceIte, hpeq, hxeq, encodePt]
        rfl
      · have hlt2 : i + 1 < 2 ^ (2 * k) + 2 ^ k := by have := Nat.two_pow_pos k; omega
        have hsub : i + 1 - 2 ^ (2 * k) = 0 := by omega
        have h0eq : natToPolyBits (2 * k) 0 = [] := by
          rw [natToPolyBits_eq (2 * k) 0 (Nat.two_pow_pos _), natToPoly_zero]
        simp only [fRaw, subfieldMap, hlt, hlt2, ↓reduceDIte, hsub, rawColPoly, rawColVec, ↓reduceIte,
                   encodePt, h0eq]
        have hz0 : (⟨linCombPoly basis 0, ptrim_idemp _, linCombPoly_len_le hbb 0⟩ : GF2Elem (2 * k)) =
            (mkGF2Field (2 * k) (natToPoly polyNat) hirr).zero := Subtype.ext (linCombPoly_zero basis)
        rw [hz0]
        have hm0 : (mkGF2Field (2 * k) (natToPoly polyNat) hirr).mul (gfOfNat (2 * k) gamma hgam)
            (fcube (mkGF2Field (2 * k) (natToPoly polyNat) hirr)
              (mkGF2Field (2 * k) (natToPoly polyNat) hirr).zero) =
            (mkGF2Field (2 * k) (natToPoly polyNat) hirr).zero := by
          simp only [fcube, f_mul_zero]
        rw [hm0, linCombPoly_zero]
        rfl)
    hcode
  rcases hlc with ⟨d1, d2, d3, d4, hsp, hw5⟩
  let H : Fin N → (Fin (4 * k + 1) → Bool) := fun i =>
    subfieldMap k polyNat gamma basis hirr hgam hbb (N + 1) hM i.succ
  have hsum_cast : ∀ (cols : List (Fin N)) (r : Fin (2 * (2 * k) + 1)),
      vecSumList (cols.map H) ⟨r.val, by have := r.isLt; omega⟩ =
      vecSumList (cols.map (fun i => fRaw i.succ)) r := by
    intro cols r
    induction cols with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, vecSumList, vecAdd, ih]; rfl
  refine ⟨H,
    fun i hz => d1 i (by funext r; exact congrFun hz ⟨r.val, by have := r.isLt; omega⟩),
    fun i j hij hz => d2 i j hij (by funext r; exact congrFun hz ⟨r.val, by have := r.isLt; omega⟩),
    fun i j u hij hiu hju hz => d3 i j u hij hiu hju (by funext r; exact congrFun hz ⟨r.val, by have := r.isLt; omega⟩),
    fun i j u v hij hiu hiv hju hjv huv hz =>
      d4 i j u v hij hiu hiv hju hjv huv (by funext r; exact congrFun hz ⟨r.val, by have := r.isLt; omega⟩),
    fun r => by
      rcases hsp ⟨r.val, by have := r.isLt; omega⟩ with ⟨cols, hc⟩
      refine ⟨cols, ?_⟩
      funext row
      have h1 := hsum_cast cols ⟨row.val, by have := row.isLt; omega⟩
      have h2 := congrFun hc ⟨row.val, by have := row.isLt; omega⟩
      rw [h1, h2]
      simp only [stdBasis]
      by_cases h : row = r
      · subst h; simp
      · have hne : row.val ≠ r.val := fun he => h (Fin.ext he)
        simp [h, hne],
    by
      rcases hw5 with ⟨i1, i2, i3, i4, i5, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, hsum⟩
      refine ⟨i1, i2, i3, i4, i5, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ?_⟩
      funext row
      have h1 := hsum_cast [i1, i2, i3, i4, i5] ⟨row.val, by have := row.isLt; omega⟩
      have h2 := congrFun hsum ⟨row.val, by have := row.isLt; omega⟩
      exact h1.trans h2⟩

/-! ### Part 7: Concrete certified theorems (pure kernel reflection `rfl`, zero `native_decide`) -/

section ConcreteCerts
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def tb17 : List Bool := [false, false, false, false, false, true, false, false]
private def tb19 : List Bool := [true, false, false, false, false, true, false, false, false]
private def tb23 : List Bool := [true, false, false, false, false, false, false, false, false, true, false]

private theorem cert17_ok : checkMultiFiber 8 poly17 tb17 fibers17 invs17 = true := rfl
private theorem cert19_ok : checkMultiFiber 9 poly19 tb19 fibers19 invs19 = true := rfl
private theorem cert21_ok : checkSubfieldCert 5 poly21 gamma21 kBasis21 kPivRows21 kPivInv21 = true := rfl
private theorem cert23_ok : checkMultiFiber 11 poly23 tb23 fibers23 invs23 = true := rfl

private theorem code17_ok : checkCodeCert 8 poly17 0 66 pivIdx17 pivInv17 w5Idx17 = true := rfl
private theorem code19_ok : checkCodeCert 9 poly19 0 14 pivIdx19 pivInv19 w5Idx19 = true := rfl
private theorem code21_ok : checkCodeCert 10 poly21 0 0 pivIdx21 pivInv21 w5Idx21 = true := rfl
private theorem code23_ok : checkCodeCert 11 poly23 0 238 pivIdx23 pivInv23 w5Idx23 = true := rfl

end ConcreteCerts

/-- OEIS A394031 lower bound `s_max(GF(2)^17) ≥ 288` (Gold `x^3`, 6 fibers; `+9` over `279`). -/
theorem sidon_lower_bound_17 :
    ∃ f : Fin 288 → (Fin 17 → Bool), ValidSidonSet 17 288 f := by
  rcases multiFiber_sound cert17_ok rfl with ⟨_, _, hv⟩
  exact ⟨_, hv⟩

/-- OEIS A394031 lower bound `s_max(GF(2)^19) ≥ 555` (Gold `x^3`, 6 fibers; `+3` over Dobbertin `552`). -/
theorem sidon_lower_bound_19 :
    ∃ f : Fin 555 → (Fin 19 → Bool), ValidSidonSet 19 555 f := by
  rcases multiFiber_sound cert19_ok rfl with ⟨_, _, hv⟩
  exact ⟨_, hv⟩

/-- OEIS A394031 lower bound `s_max(GF(2)^21) ≥ 1087` (Theorem 1 at `k = 5`; `+18` over `1069`). -/
theorem sidon_lower_bound_21 :
    ∃ f : Fin 1087 → (Fin 21 → Bool), ValidSidonSet 21 1087 f := by
  rcases subfieldCert_sound cert21_ok rfl with ⟨_, _, _, hv⟩
  exact ⟨_, hv⟩

/-- OEIS A394031 lower bound `s_max(GF(2)^23) ≥ 2121` (Gold `x^3`, 7 fibers; `+9` over `2112`). -/
theorem sidon_lower_bound_23 :
    ∃ f : Fin 2121 → (Fin 23 → Bool), ValidSidonSet 23 2121 f := by
  rcases multiFiber_sound cert23_ok rfl with ⟨_, _, hv⟩
  exact ⟨_, hv⟩

/-- Existence of a binary linear `[287, 270, 5]_2` code (exact minimum distance `5`). -/
theorem linear_code_287_270_5 :
    ∃ H : Fin 287 → (Fin 17 → Bool), ValidLinearCode5 17 287 H :=
  multiFiber_code_sound cert17_ok rfl rfl (by omega) code17_ok

/-- Existence of a binary linear `[554, 535, 5]_2` code (exact minimum distance `5`). -/
theorem linear_code_554_535_5 :
    ∃ H : Fin 554 → (Fin 19 → Bool), ValidLinearCode5 19 554 H :=
  multiFiber_code_sound cert19_ok rfl rfl (by omega) code19_ok

/-- Existence of a binary linear `[1086, 1065, 5]_2` code (exact minimum distance `5`). -/
theorem linear_code_1086_1065_5 :
    ∃ H : Fin 1086 → (Fin 21 → Bool), ValidLinearCode5 21 1086 H :=
  subfield_code_sound cert21_ok rfl (by omega) code21_ok

/-- Existence of a binary linear `[2120, 2097, 5]_2` code (exact minimum distance `5`). -/
theorem linear_code_2120_2097_5 :
    ∃ H : Fin 2120 → (Fin 23 → Bool), ValidLinearCode5 23 2120 H :=
  multiFiber_code_sound cert23_ok rfl rfl (by omega) code23_ok

end SidonA394031


