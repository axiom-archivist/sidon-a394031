module

public section

/-!
# Self-Contained `GF(2)[X]` Quotient Field Construction (Zero Mathlib)

Constructs the finite field `GF(2^m) = GF(2)[X] / (p)` for any monic polynomial
`p : List Bool` of degree `m ≥ 1` passing exact trial-division irreducibility
up to degree `⌊m / 2⌋`, using pure structural recursion on little-endian
`List Bool` polynomials and `Bool.xor`.

Contains zero `sorry`, zero `native_decide`, and zero external dependencies.
-/

namespace SidonA394031

/-- Little-endian binary polynomial over `GF(2)`: entry `i` is the coefficient of `X^i`. -/
abbrev Poly := List Bool

/-- Coefficient of `X^i` in `p` (zero-padded beyond `p.length`). -/
@[expose] def pcoeff (p : Poly) (i : Nat) : Bool :=
  match p, i with
  | [], _ => false
  | b :: _, 0 => b
  | _ :: r, i + 1 => pcoeff r i

/-- Remove trailing `false` coefficients to obtain the canonical representation. -/
@[expose] def ptrim : Poly → Poly
  | [] => []
  | b :: r =>
    match ptrim r with
    | [] => if b then [true] else []
    | r' => b :: r'

/-- Pointwise polynomial equality (equality modulo trailing zeros). -/
@[expose] def peq (p q : Poly) : Prop := ∀ i, pcoeff p i = pcoeff q i

/-- Shifted degree: `0` for the zero polynomial, and `deg(p) + 1` for nonzero `p`. -/
@[expose] def pdeg (p : Poly) : Nat := (ptrim p).length

/-- Polynomial addition over `GF(2)` (coefficientwise XOR). -/
@[expose] def padd : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => xor a b :: padd p q

/-- Polynomial multiplication over `GF(2)`. -/
@[expose] def pmul : Poly → Poly → Poly
  | [], _ => []
  | b :: p, q => padd (if b then q else []) (false :: pmul p q)

/-- Horner step for Euclidean division by canonical nonzero `bt` of length `db`. -/
@[expose] def divStep (bt : Poly) (db : Nat) (acc : Poly × Poly) (c : Bool) : Poly × Poly :=
  let r1 := ptrim (c :: acc.2)
  if r1.length == db then (true :: acc.1, ptrim (padd r1 bt))
  else (false :: acc.1, r1)

/-- Euclidean division `(q, r)` of `a` by `b` in `GF(2)[X]`. -/
@[expose] def pdivmod (a b : Poly) : Poly × Poly :=
  let bt := ptrim b
  match bt.length with
  | 0 => ([], ptrim a)
  | db => a.reverse.foldl (divStep bt db) ([], [])

/-- Polynomial remainder modulo `b` (canonicalized). -/
@[expose] def pmod (a b : Poly) : Poly := (pdivmod a b).2

/-- Fuel-bounded extended Euclidean algorithm returning `(g, u, v)` with `g ≈ u*a + v*b`. -/
@[expose] def pgcdExtAux : Nat → Poly → Poly → Poly × Poly × Poly
  | 0, a, _ => (ptrim a, [true], [])
  | fuel + 1, a, b =>
    match ptrim b with
    | [] => (ptrim a, [true], [])
    | bt =>
      let qr := pdivmod a bt
      let res := pgcdExtAux fuel bt qr.2
      (res.1, res.2.2, padd res.2.1 (pmul res.2.2 qr.1))

/-- Extended Euclidean algorithm in `GF(2)[X]`. -/
@[expose] def pgcdExt (a b : Poly) : Poly × Poly × Poly :=
  pgcdExtAux (pdeg b + 1) a b

/-- Convert a natural number to its canonical little-endian binary polynomial. -/
@[expose] def natToPoly : Nat → Poly
  | 0 => []
  | n + 1 =>
    let k := n + 1
    (k % 2 == 1) :: natToPoly (k / 2)
termination_by n => n

/-- Structural (fuelled) conversion of a natural number `< 2^fuel` to its canonical binary polynomial. -/
@[expose] def natToPolyBits : Nat → Nat → Poly
  | 0, _ => []
  | fuel + 1, n =>
    if n == 0 then []
    else (n % 2 == 1) :: natToPolyBits fuel (n / 2)

/-- Convert a binary polynomial to its natural number encoding `∑ p_i 2^i`. -/
@[expose] def polyToNat : Poly → Nat
  | [] => 0
  | b :: r => (if b then 1 else 0) + 2 * polyToNat r

/-- Check `f d = true` for all `d` with `lo ≤ d < lo + count`. -/
@[expose] def allFrom (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, count + 1 => f lo && allFrom f (lo + 1) count

/-- Binary-tree check over all `2^d` polynomials obtained by prepending `d` bits to `acc`. -/
@[expose] def allMonicDeg (f : Poly → Bool) : Nat → Poly → Bool
  | 0, acc => f acc
  | d + 1, acc => allMonicDeg f d (false :: acc) && allMonicDeg f d (true :: acc)

/-- Trial-division irreducibility certificate for degree `m ≥ 1` (recursion depth `≤ m / 2`). -/
@[expose] def isIrredBool (p : Poly) (m : Nat) : Bool :=
  (m ≥ 1) && (pdeg p == m + 1) &&
    allFrom (fun d => allMonicDeg (fun g => !(pmod p g).isEmpty) d [true]) 1 (m / 2)

/-! ### Basic `pcoeff` and `ptrim` lemmas -/

theorem pcoeff_nil (i : Nat) : pcoeff [] i = false := rfl

theorem pcoeff_ptrim (p : Poly) (i : Nat) : pcoeff (ptrim p) i = pcoeff p i := by
  induction p generalizing i with
  | nil => rfl
  | cons b r ih =>
    simp only [ptrim]
    cases h : ptrim r with
    | nil =>
      cases b <;> cases i
      · rfl
      · rename_i i; change false = pcoeff r i; rw [← ih i, h]; rfl
      · rfl
      · rename_i i; change false = pcoeff r i; rw [← ih i, h]; rfl
    | cons c r' =>
      cases i
      · rfl
      · rename_i i; change pcoeff (c :: r') i = pcoeff r i; rw [← ih i, h]

theorem peq_refl (p : Poly) : peq p p := fun _ => rfl
theorem peq_symm {p q : Poly} (h : peq p q) : peq q p := fun i => (h i).symm
theorem peq_trans {p q r : Poly} (h1 : peq p q) (h2 : peq q r) : peq p r :=
  fun i => (h1 i).trans (h2 i)
theorem peq_ptrim (p : Poly) : peq (ptrim p) p := fun i => pcoeff_ptrim p i

theorem ptrim_nil_of_zero {p : Poly} (h : ∀ i, pcoeff p i = false) : ptrim p = [] := by
  induction p with
  | nil => rfl
  | cons b r ih =>
    have hb : b = false := h 0
    have hr : ptrim r = [] := ih (fun i => h (i + 1))
    simp [ptrim, hb, hr]

theorem ptrim_eq_of_peq {p q : Poly} (h : peq p q) : ptrim p = ptrim q := by
  induction p generalizing q with
  | nil => exact (ptrim_nil_of_zero (fun i => (h i).symm)).symm
  | cons a r ih =>
    cases q with
    | nil => exact ptrim_nil_of_zero h
    | cons b s =>
      have hab : a = b := h 0
      have hrs : ptrim r = ptrim s := ih (fun i => h (i + 1))
      simp [ptrim, hab, hrs]

theorem ptrim_idemp (p : Poly) : ptrim (ptrim p) = ptrim p :=
  ptrim_eq_of_peq (peq_ptrim p)

theorem pdeg_congr {p q : Poly} (h : peq p q) : pdeg p = pdeg q := by
  simp [pdeg, ptrim_eq_of_peq h]

theorem ptrim_length_le (p : Poly) : (ptrim p).length ≤ p.length := by
  induction p with
  | nil => simp [ptrim]
  | cons b r ih =>
    simp only [ptrim]
    cases h : ptrim r with
    | nil => cases b <;> simp
    | cons c r' => rw [h] at ih; simp only [List.length_cons] at ih ⊢; omega

theorem pcoeff_eq_false_of_ge_len {p : Poly} {i : Nat} (h : p.length ≤ i) : pcoeff p i = false := by
  induction p generalizing i with
  | nil => rfl
  | cons _ r ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih (by simp at h; omega)

theorem pcoeff_eq_false_of_ge_deg {p : Poly} {i : Nat} (h : pdeg p ≤ i) : pcoeff p i = false := by
  rw [← pcoeff_ptrim]
  exact pcoeff_eq_false_of_ge_len h

theorem ptrim_top_true {p : Poly} (h : ptrim p ≠ []) : pcoeff p (pdeg p - 1) = true := by
  rw [← pcoeff_ptrim]
  simp only [pdeg]
  induction p with
  | nil => exact absurd rfl h
  | cons b r ih =>
    simp only [ptrim] at h ⊢
    cases hr : ptrim r with
    | nil =>
      rw [hr] at h
      cases b
      · exact absurd rfl h
      · rfl
    | cons c r' =>
      have hne : ptrim r ≠ [] := by rw [hr]; intro hc; cases hc
      have iht := ih hne
      rw [hr] at iht
      simp only [List.length_cons, Nat.add_sub_cancel] at iht ⊢
      exact iht

theorem pdeg_le_of_coeff_zero {p : Poly} {n : Nat} (h : ∀ i, n ≤ i → pcoeff p i = false) :
    pdeg p ≤ n := by
  by_cases hz : ptrim p = []
  · simp [pdeg, hz]
  · by_cases hlt : pdeg p ≤ n
    · exact hlt
    · have ht := ptrim_top_true hz
      have hf := h (pdeg p - 1) (by omega)
      rw [ht] at hf; cases hf

/-! ### Ring axioms for `padd` and `pmul` modulo `peq` -/

theorem pcoeff_padd (p q : Poly) (i : Nat) : pcoeff (padd p q) i = xor (pcoeff p i) (pcoeff q i) := by
  induction p generalizing q i with
  | nil => simp [padd, pcoeff]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, pcoeff]
    | cons b q =>
      cases i with
      | zero => rfl
      | succ i => exact ih q i

theorem padd_comm (p q : Poly) : peq (padd p q) (padd q p) := fun i => by
  simp [pcoeff_padd, Bool.xor_comm]

theorem padd_assoc (p q r : Poly) : peq (padd (padd p q) r) (padd p (padd q r)) := fun i => by
  simp [pcoeff_padd]

theorem padd_nil_right (p : Poly) : peq (padd p []) p := fun i => by
  simp [pcoeff_padd, pcoeff_nil]

theorem padd_nil_left (p : Poly) : peq (padd [] p) p := fun i => by
  simp [pcoeff_padd, pcoeff_nil]

theorem padd_self (p : Poly) : peq (padd p p) [] := fun i => by
  simp [pcoeff_padd, pcoeff_nil]

theorem padd_congr {p p' q q' : Poly} (hp : peq p p') (hq : peq q q') :
    peq (padd p q) (padd p' q') := fun i => by
  simp [pcoeff_padd, hp i, hq i]

theorem pdeg_padd_le (p q : Poly) : pdeg (padd p q) ≤ max (pdeg p) (pdeg q) := by
  apply pdeg_le_of_coeff_zero
  intro i hi
  rw [pcoeff_padd, pcoeff_eq_false_of_ge_deg (by omega), pcoeff_eq_false_of_ge_deg (by omega)]
  rfl

theorem pcoeff_cons_false (p : Poly) (i : Nat) :
    pcoeff (false :: p) i = match i with | 0 => false | j + 1 => pcoeff p j := by
  cases i <;> rfl

theorem pcoeff_cond (b : Bool) (q : Poly) (i : Nat) :
    pcoeff (if b then q else []) i = (b && pcoeff q i) := by
  cases b <;> rfl

theorem pmul_left_distrib (p q r : Poly) :
    peq (pmul p (padd q r)) (padd (pmul p q) (pmul p r)) := by
  induction p with
  | nil => intro i; simp [pmul, padd, pcoeff_nil]
  | cons b p ih =>
    intro i
    simp only [pmul, pcoeff_padd]
    have hshift : pcoeff (false :: pmul p (padd q r)) i =
        xor (pcoeff (false :: pmul p q) i) (pcoeff (false :: pmul p r) i) := by
      cases i with
      | zero => rfl
      | succ j => exact (ih j).trans (pcoeff_padd _ _ j)
    rw [hshift, pcoeff_cond, pcoeff_cond, pcoeff_cond, pcoeff_padd]
    cases b <;> cases (pcoeff q i) <;> cases (pcoeff r i) <;>
      cases (pcoeff (false :: pmul p q) i) <;> cases (pcoeff (false :: pmul p r) i) <;> rfl

theorem pmul_right_distrib (p q r : Poly) :
    peq (pmul (padd p q) r) (padd (pmul p r) (pmul q r)) := by
  induction p generalizing q with
  | nil => intro i; simp [pmul, padd]
  | cons a p ih =>
    cases q with
    | nil => intro i; simp [pmul, padd, pcoeff_padd, pcoeff_nil]
    | cons b q =>
      intro i
      simp only [padd, pmul, pcoeff_padd]
      have hshift : pcoeff (false :: pmul (padd p q) r) i =
          xor (pcoeff (false :: pmul p r) i) (pcoeff (false :: pmul q r) i) := by
        cases i with
        | zero => rfl
        | succ j => exact (ih q j).trans (pcoeff_padd _ _ j)
      rw [hshift, pcoeff_cond, pcoeff_cond, pcoeff_cond]
      cases a <;> cases b <;> cases (pcoeff r i) <;>
        cases (pcoeff (false :: pmul p r) i) <;> cases (pcoeff (false :: pmul q r) i) <;> rfl

theorem pmul_nil_right (p : Poly) : peq (pmul p []) [] := by
  induction p with
  | nil => exact peq_refl []
  | cons b p ih =>
    intro i
    simp only [pmul, pcoeff_padd, pcoeff_nil]
    have hb : pcoeff (if b then [] else []) i = false := by cases b <;> rfl
    rw [hb, Bool.false_xor]; cases i with | zero => rfl | succ j => exact ih j

theorem pmul_cons_false_right (p q : Poly) : peq (pmul p (false :: q)) (false :: pmul p q) := by
  induction p with
  | nil => intro i; cases i <;> rfl
  | cons b p ih =>
    intro i
    cases i with
    | zero => cases b <;> rfl
    | succ j =>
      simp only [pmul, pcoeff_padd]
      change xor (pcoeff (if b then false :: q else []) (j + 1)) (pcoeff (pmul p (false :: q)) j) =
             pcoeff (padd (if b then q else []) (false :: pmul p q)) j
      rw [pcoeff_padd, pcoeff_cond, pcoeff_cond, ih j]; rfl

theorem pmul_singleton_right (p : Poly) (b : Bool) : peq (pmul p [b]) (if b then p else []) := by
  induction p with
  | nil => cases b <;> exact peq_refl []
  | cons a p ih =>
    intro i
    simp only [pmul, pcoeff_padd]
    cases i with
    | zero => cases a <;> cases b <;> rfl
    | succ j =>
      rw [pcoeff_cond]; cases a <;> cases b <;> simp [pcoeff, ih j]

theorem pmul_comm (p q : Poly) : peq (pmul p q) (pmul q p) := by
  induction q generalizing p with
  | nil => exact pmul_nil_right p
  | cons b q ih =>
    have hsplit : peq (b :: q) (padd [b] (false :: q)) := by
      intro i; cases i <;> simp [padd, pcoeff]
    have hcongr_r : ∀ r s, peq r s → peq (pmul p r) (pmul p s) := by
      intro r s hrs
      induction p with
      | nil => exact peq_refl []
      | cons a p' ihp =>
        intro i; simp only [pmul, pcoeff_padd]
        have h1 : pcoeff (if a then r else []) i = pcoeff (if a then s else []) i := by
          cases a <;> simp [hrs i]
        have h2 : pcoeff (false :: pmul p' r) i = pcoeff (false :: pmul p' s) i := by
          cases i with | zero => rfl | succ j => exact ihp j
        rw [h1, h2]
    refine peq_trans (hcongr_r _ _ hsplit) ?_
    refine peq_trans (pmul_left_distrib p [b] (false :: q)) ?_
    intro i
    simp only [pmul, pcoeff_padd]
    rw [pmul_singleton_right p b i, pmul_cons_false_right p q i]
    cases i with
    | zero => rfl
    | succ j => change xor _ (pcoeff (pmul p q) j) = xor _ (pcoeff (pmul q p) j); rw [ih p j]

theorem pmul_congr_right (p : Poly) {q q' : Poly} (hq : peq q q') : peq (pmul p q) (pmul p q') := by
  induction p with
  | nil => exact peq_refl []
  | cons a p ih =>
    intro i; simp only [pmul, pcoeff_padd]
    have h1 : pcoeff (if a then q else []) i = pcoeff (if a then q' else []) i := by
      cases a <;> simp [hq i]
    have h2 : pcoeff (false :: pmul p q) i = pcoeff (false :: pmul p q') i := by
      cases i with | zero => rfl | succ j => exact ih j
    rw [h1, h2]

theorem pmul_congr {p p' q q' : Poly} (hp : peq p p') (hq : peq q q') :
    peq (pmul p q) (pmul p' q') :=
  peq_trans (pmul_congr_right p hq)
    (peq_trans (pmul_comm p q') (peq_trans (pmul_congr_right q' hp) (pmul_comm q' p')))

theorem pmul_one_right (p : Poly) : peq (pmul p [true]) p := pmul_singleton_right p true

theorem pmul_assoc (p q r : Poly) : peq (pmul (pmul p q) r) (pmul p (pmul q r)) := by
  induction p with
  | nil => exact peq_refl []
  | cons b p ih =>
    simp only [pmul]
    refine peq_trans (pmul_right_distrib _ _ r) ?_
    apply padd_congr
    · cases b
      · exact peq_refl []
      · exact peq_refl _
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact ih j

/-! ### Degree formula for `pmul` -/

theorem pcoeff_pmul_zero_above (p q : Poly) {dp dq i : Nat}
    (hp : ∀ j, dp ≤ j → pcoeff p j = false)
    (hq : ∀ k, dq ≤ k → pcoeff q k = false)
    (hi : dp + dq ≤ i + 1) (hp0 : 0 < dp) (_hq0 : 0 < dq) :
    pcoeff (pmul p q) i = false := by
  induction p generalizing dp i with
  | nil => rfl
  | cons b p ih =>
    simp only [pmul, pcoeff_padd]
    have h1 : pcoeff (if b then q else []) i = false := by
      cases b
      · rfl
      · exact hq i (by omega)
    rw [h1, Bool.false_xor]
    cases i with
    | zero => rfl
    | succ j =>
      cases dp with
      | zero => omega
      | succ dp' =>
        cases dp' with
        | zero =>
          have hpz : peq p [] := fun t => hp (t + 1) (by omega)
          exact pmul_congr hpz (peq_refl q) j
        | succ dp'' =>
          exact ih (dp := dp'' + 1) (fun t ht => hp (t + 1) (by omega)) (by omega) (by omega)

theorem pcoeff_pmul_top (p q : Poly) {dp dq : Nat}
    (hpt : pcoeff p dp = true) (hpz : ∀ j, dp < j → pcoeff p j = false)
    (hqt : pcoeff q dq = true) (hqz : ∀ k, dq < k → pcoeff q k = false) :
    pcoeff (pmul p q) (dp + dq) = true := by
  induction p generalizing dp with
  | nil => simp [pcoeff] at hpt
  | cons b p ih =>
    simp only [pmul, pcoeff_padd]
    cases dp with
    | zero =>
      change b = true at hpt
      have hpnil : peq p [] := fun t => hpz (t + 1) (by omega)
      have h2 : pcoeff (false :: pmul p q) (0 + dq) = false := by
        cases dq with
        | zero => rfl
        | succ j => rw [Nat.zero_add]; exact pmul_congr hpnil (peq_refl q) j
      rw [pcoeff_cond, hpt, h2, Nat.zero_add, hqt]; rfl
    | succ dp' =>
      have h1 : pcoeff (if b then q else []) (dp' + 1 + dq) = false := by
        cases b
        · rfl
        · exact hqz (dp' + 1 + dq) (by omega)
      rw [h1, Bool.false_xor]
      rw [show dp' + 1 + dq = (dp' + dq) + 1 by omega]
      exact ih hpt (fun t ht => hpz (t + 1) (by omega))

theorem pdeg_pmul {p q : Poly} (hp : ptrim p ≠ []) (hq : ptrim q ≠ []) :
    pdeg (pmul p q) = pdeg p + pdeg q - 1 := by
  have hdp : 0 < pdeg p := by
    simp only [pdeg]; cases h : ptrim p with | nil => exact absurd h hp | cons _ _ => simp
  have hdq : 0 < pdeg q := by
    simp only [pdeg]; cases h : ptrim q with | nil => exact absurd h hq | cons _ _ => simp
  have hle : pdeg (pmul p q) ≤ pdeg p + pdeg q - 1 := by
    apply pdeg_le_of_coeff_zero
    intro i hi
    exact pcoeff_pmul_zero_above p q
      (fun _ hj => pcoeff_eq_false_of_ge_deg hj)
      (fun _ hk => pcoeff_eq_false_of_ge_deg hk)
      (by omega) hdp hdq
  have htop : pcoeff (pmul p q) ((pdeg p - 1) + (pdeg q - 1)) = true :=
    pcoeff_pmul_top p q
      (ptrim_top_true hp) (fun _ hj => pcoeff_eq_false_of_ge_deg (by omega))
      (ptrim_top_true hq) (fun _ hk => pcoeff_eq_false_of_ge_deg (by omega))
  by_cases heq : pdeg (pmul p q) < pdeg p + pdeg q - 1
  · have hf := pcoeff_eq_false_of_ge_deg (p := pmul p q) (i := (pdeg p - 1) + (pdeg q - 1)) (by omega)
    rw [htop] at hf; cases hf
  · omega

/-! ### Euclidean division correctness & remainder uniqueness -/

theorem divStep_spec {bt : Poly} (hbt : ptrim bt = bt) (hdb : 0 < bt.length)
    {a q r : Poly} (_hr_trim : ptrim r = r) (hr_lt : r.length < bt.length)
    (heq : peq a (padd (pmul q bt) r)) (c : Bool) :
    let res := divStep bt bt.length (q, r) c
    ptrim res.2 = res.2 ∧ res.2.length < bt.length ∧
      peq (c :: a) (padd (pmul res.1 bt) res.2) := by
  simp only [divStep]
  have hr1_le : (ptrim (c :: r)).length ≤ bt.length := by
    have := ptrim_length_le (c :: r); simp at this; omega
  have hcons_eq : peq (c :: a) (padd (pmul (false :: q) bt) (ptrim (c :: r))) := by
    intro i
    simp only [pmul, pcoeff_padd, pcoeff_cond, Bool.false_and, Bool.false_xor, pcoeff_ptrim]
    cases i with
    | zero => exact (Bool.false_xor c).symm
    | succ j => exact (heq j).trans (pcoeff_padd _ _ j)
  by_cases hlen : (ptrim (c :: r)).length = bt.length
  · simp only [hlen, beq_self_eq_true, ↓reduceIte]
    refine ⟨ptrim_idemp _, ?_, ?_⟩
    · have htop1 : pcoeff (ptrim (c :: r)) (bt.length - 1) = true := by
        have hne : ptrim (ptrim (c :: r)) ≠ [] := by
          rw [ptrim_idemp]; intro hc; rw [hc] at hlen; simp at hlen; omega
        have ht := ptrim_top_true hne
        simp only [pdeg, ptrim_idemp, hlen] at ht; exact ht
      have htop2 : pcoeff bt (bt.length - 1) = true := by
        have hne : ptrim bt ≠ [] := by rw [hbt]; intro hc; rw [hc] at hdb; simp at hdb
        have ht := ptrim_top_true hne
        simp only [pdeg, hbt] at ht; exact ht
      have hlt : pdeg (padd (ptrim (c :: r)) bt) ≤ bt.length - 1 := by
        apply pdeg_le_of_coeff_zero
        intro i hi
        rw [pcoeff_padd]
        by_cases hie : i = bt.length - 1
        · subst hie; rw [htop1, htop2]; rfl
        · rw [pcoeff_eq_false_of_ge_len (by omega), pcoeff_eq_false_of_ge_len (by omega)]; rfl
      simp only [pdeg] at hlt; omega
    · intro i
      rw [hcons_eq i]
      simp only [pmul, pcoeff_padd, pcoeff_ptrim]
      simp only [↓reduceIte, pcoeff_cond, Bool.false_and, Bool.false_xor]
      cases (pcoeff bt i) <;> cases (pcoeff (false :: pmul q bt) i) <;>
        cases (pcoeff (c :: r) i) <;> rfl
  · have hbeq : ((ptrim (c :: r)).length == bt.length) = false := beq_false_of_ne hlen
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ⟨ptrim_idemp _, by omega, hcons_eq⟩

theorem pdivmod_spec (a : Poly) {b : Poly} (hb : ptrim b ≠ []) :
    let qr := pdivmod a b
    ptrim qr.2 = qr.2 ∧ pdeg qr.2 < pdeg b ∧ peq a (padd (pmul qr.1 b) qr.2) := by
  simp only [pdivmod]
  have hbt_len : 0 < (ptrim b).length := by
    cases h : ptrim b with | nil => exact absurd h hb | cons _ _ => simp
  have hmain :
      let res := a.reverse.foldl (divStep (ptrim b) (ptrim b).length) ([], [])
      ptrim res.2 = res.2 ∧ res.2.length < (ptrim b).length ∧
        peq a (padd (pmul res.1 (ptrim b)) res.2) := by
    induction a with
    | nil => exact ⟨rfl, hbt_len, peq_refl []⟩
    | cons c xs ih =>
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact divStep_spec (ptrim_idemp b) hbt_len ih.1 ih.2.1 ih.2.2 c
  generalize hm : (ptrim b).length = db at hbt_len hmain ⊢
  cases db with
  | zero => omega
  | succ db' =>
    refine ⟨hmain.1, ?_, ?_⟩
    · simp only [pdeg, hmain.1, hm]; exact hmain.2.1
    · exact peq_trans hmain.2.2 (padd_congr (pmul_congr_right _ (peq_ptrim b)) (peq_refl _))

theorem pmod_trim (a : Poly) {b : Poly} (hb : ptrim b ≠ []) : ptrim (pmod a b) = pmod a b :=
  (pdivmod_spec a hb).1

theorem pmod_deg_lt (a : Poly) {b : Poly} (hb : ptrim b ≠ []) : pdeg (pmod a b) < pdeg b :=
  (pdivmod_spec a hb).2.1

theorem pmod_unique {b r1 r2 q : Poly} (hb : ptrim b ≠ [])
    (h1 : pdeg r1 < pdeg b) (h2 : pdeg r2 < pdeg b)
    (h : peq (padd r1 r2) (pmul q b)) : ptrim r1 = ptrim r2 := by
  by_cases hq : ptrim q = []
  · have hq0 : peq q [] := fun i => by rw [← pcoeff_ptrim, hq]
    have hz : peq (padd r1 r2) [] :=
      peq_trans h (pmul_congr hq0 (peq_refl b))
    apply ptrim_eq_of_peq
    intro i
    have hi := hz i
    rw [pcoeff_padd, pcoeff_nil] at hi
    cases hr1 : pcoeff r1 i <;> cases hr2 : pcoeff r2 i <;> simp [hr1, hr2] at hi ⊢
  · have hd := pdeg_pmul hq hb
    have hdq : 0 < pdeg q := by
      simp only [pdeg]; cases hc : ptrim q with | nil => exact absurd hc hq | cons _ _ => simp
    have hle := pdeg_padd_le r1 r2
    rw [pdeg_congr h, hd] at hle
    omega

theorem pmod_eq_of_congr {a1 a2 b q : Poly} (hb : ptrim b ≠ [])
    (h : peq (padd a1 a2) (pmul q b)) : pmod a1 b = pmod a2 b := by
  have s1 := pdivmod_spec a1 hb
  have s2 := pdivmod_spec a2 hb
  have hdiff : peq (padd (pmod a1 b) (pmod a2 b)) (pmul (padd q (padd (pdivmod a1 b).1 (pdivmod a2 b).1)) b) := by
    intro i
    have h0 := h i
    have h1 := s1.2.2 i
    have h2 := s2.2.2 i
    have hd1 := pmul_right_distrib q (padd (pdivmod a1 b).1 (pdivmod a2 b).1) b i
    have hd2 := pmul_right_distrib (pdivmod a1 b).1 (pdivmod a2 b).1 b i
    simp only [pcoeff_padd, pmod] at h0 h1 h2 hd1 hd2 ⊢
    rw [hd1, hd2, ← h0, h1, h2]
    cases (pcoeff (pmul (pdivmod a1 b).1 b) i) <;> cases (pcoeff (pdivmod a1 b).2 i) <;>
      cases (pcoeff (pmul (pdivmod a2 b).1 b) i) <;> cases (pcoeff (pdivmod a2 b).2 i) <;> rfl
  have hu := pmod_unique hb s1.2.1 s2.2.1 hdiff
  rw [s1.1, s2.1] at hu
  exact hu

theorem pmod_congr {a1 a2 b : Poly} (hb : ptrim b ≠ []) (h : peq a1 a2) :
    pmod a1 b = pmod a2 b :=
  pmod_eq_of_congr (q := []) hb (fun i => by simp [pcoeff_padd, h i, pmul, pcoeff_nil])

theorem pmod_eq_self {a b : Poly} (hb : ptrim b ≠ []) (ha : ptrim a = a) (hdeg : pdeg a < pdeg b) :
    pmod a b = a := by
  have s := pdivmod_spec a hb
  have hdiff : peq (padd (pmod a b) a) (pmul (pdivmod a b).1 b) := by
    intro i; have h1 := s.2.2 i; simp only [pcoeff_padd, pmod] at h1 ⊢
    rw [h1]; cases (pcoeff (pmul (pdivmod a b).1 b) i) <;> cases (pcoeff (pdivmod a b).2 i) <;> rfl
  have hu := pmod_unique hb s.2.1 hdeg hdiff
  rw [s.1, ha] at hu; exact hu

theorem pmod_padd (a1 a2 b : Poly) (hb : ptrim b ≠ []) :
    pmod (padd a1 a2) b = ptrim (padd (pmod a1 b) (pmod a2 b)) := by
  have s1 := pdivmod_spec a1 hb
  have s2 := pdivmod_spec a2 hb
  have hsum : pdeg (ptrim (padd (pmod a1 b) (pmod a2 b))) < pdeg b := by
    rw [pdeg_congr (peq_ptrim _)]
    have := pdeg_padd_le (pmod a1 b) (pmod a2 b)
    have h1 := s1.2.1; have h2 := s2.2.1; simp only [pmod] at this ⊢; omega
  have heq : pmod (padd a1 a2) b = pmod (ptrim (padd (pmod a1 b) (pmod a2 b))) b := by
    apply pmod_eq_of_congr (q := padd (pdivmod a1 b).1 (pdivmod a2 b).1) hb
    intro i
    have h1 := s1.2.2 i; have h2 := s2.2.2 i
    have hd := pmul_right_distrib (pdivmod a1 b).1 (pdivmod a2 b).1 b i
    simp only [pcoeff_padd, pcoeff_ptrim, pmod] at h1 h2 hd ⊢
    rw [h1, h2, hd]
    cases (pcoeff (pmul (pdivmod a1 b).1 b) i) <;> cases (pcoeff (pdivmod a1 b).2 i) <;>
      cases (pcoeff (pmul (pdivmod a2 b).1 b) i) <;> cases (pcoeff (pdivmod a2 b).2 i) <;> rfl
  rw [heq, pmod_eq_self hb (ptrim_idemp _) hsum]

theorem pmod_pmul_left (a c b : Poly) (hb : ptrim b ≠ []) :
    pmod (pmul (pmod a b) c) b = pmod (pmul a c) b := by
  have s := pdivmod_spec a hb
  apply pmod_eq_of_congr (q := pmul (pdivmod a b).1 c) hb
  have h1 : peq (pmul a c) (padd (pmul (pmul (pdivmod a b).1 b) c) (pmul (pmod a b) c)) :=
    peq_trans (pmul_congr s.2.2 (peq_refl c)) (pmul_right_distrib _ _ c)
  have h2 : peq (pmul (pmul (pdivmod a b).1 b) c) (pmul (pmul (pdivmod a b).1 c) b) :=
    peq_trans (pmul_assoc _ b c) (peq_trans (pmul_congr_right _ (pmul_comm b c)) (peq_symm (pmul_assoc _ c b)))
  intro i
  rw [pcoeff_padd, h1 i, pcoeff_padd, h2 i]
  cases (pcoeff (pmul (pmod a b) c) i) <;> cases (pcoeff (pmul (pmul (pdivmod a b).1 c) b) i) <;> rfl

theorem pmod_pmul_right (a c b : Poly) (hb : ptrim b ≠ []) :
    pmod (pmul a (pmod c b)) b = pmod (pmul a c) b := by
  rw [pmod_congr hb (pmul_comm a (pmod c b)), pmod_pmul_left c a b hb, pmod_congr hb (pmul_comm c a)]

/-! ### Divisibility, Bézout's identity, and trial-division irreducibility -/

def pdivides (g a : Poly) : Prop := ∃ q, peq a (pmul g q)

theorem pdivides_refl (a : Poly) : pdivides a a := ⟨[true], peq_symm (pmul_one_right a)⟩

theorem pdivides_congr_left {g g' a : Poly} (hg : peq g g') (h : pdivides g a) : pdivides g' a :=
  let ⟨q, hq⟩ := h; ⟨q, peq_trans hq (pmul_congr hg (peq_refl q))⟩

theorem pdivides_congr_right {g a a' : Poly} (ha : peq a a') (h : pdivides g a) : pdivides g a' :=
  let ⟨q, hq⟩ := h; ⟨q, peq_trans (peq_symm ha) hq⟩

theorem pdivides_padd {g a b : Poly} (ha : pdivides g a) (hb : pdivides g b) :
    pdivides g (padd a b) := by
  rcases ha with ⟨q1, hq1⟩; rcases hb with ⟨q2, hq2⟩
  exact ⟨padd q1 q2, peq_trans (padd_congr hq1 hq2) (peq_symm (pmul_left_distrib g q1 q2))⟩

theorem pdivides_pmul_left {g a : Poly} (c : Poly) (ha : pdivides g a) : pdivides g (pmul c a) := by
  rcases ha with ⟨q, hq⟩
  exact ⟨pmul c q, peq_trans (pmul_congr_right c hq)
    (peq_trans (peq_symm (pmul_assoc c g q))
      (peq_trans (pmul_congr (pmul_comm c g) (peq_refl q)) (pmul_assoc g c q)))⟩

theorem pdivides_zero (g : Poly) : pdivides g [] :=
  ⟨[], peq_symm (pmul_nil_right g)⟩

theorem pgcdExtAux_spec : ∀ fuel a b, pdeg b < fuel →
    let res := pgcdExtAux fuel a b
    ptrim res.1 = res.1 ∧ pdivides res.1 a ∧ pdivides res.1 b ∧
      peq res.1 (padd (pmul res.2.1 a) (pmul res.2.2 b))
  | 0, _, _, h => by omega
  | fuel + 1, a, b, h => by
    simp only [pgcdExtAux]
    cases hbt : ptrim b with
    | nil =>
      have hb0 : peq b [] := fun i => by rw [← pcoeff_ptrim, hbt]
      refine ⟨ptrim_idemp a, pdivides_congr_left (peq_symm (peq_ptrim a)) (pdivides_refl a),
              pdivides_congr_right (peq_symm hb0) (pdivides_zero _), ?_⟩
      intro i
      rw [pcoeff_ptrim, pcoeff_padd, pmul_comm [true] a i, pmul_one_right a i,
          show pcoeff (pmul [] b) i = false from rfl]
      exact (Bool.xor_false _).symm
    | cons c r' =>
      have hne : ptrim b ≠ [] := by rw [hbt]; intro hc; cases hc
      have hbt_eq : peq (c :: r') b := by rw [← hbt]; exact peq_ptrim b
      have hbt_ne : ptrim (c :: r') ≠ [] := by
        rw [← hbt, ptrim_idemp]; exact hne
      have hs := pdivmod_spec a hbt_ne
      have hlt : pdeg (pdivmod a (c :: r')).2 < fuel := by
        have h1 := hs.2.1
        have h2 : pdeg (c :: r') = pdeg b := pdeg_congr hbt_eq
        omega
      have ih := pgcdExtAux_spec fuel (c :: r') (pdivmod a (c :: r')).2 hlt
      rcases ih with ⟨htr, hdb, hdr, hbez⟩
      let qr := pdivmod a (c :: r')
      let res := pgcdExtAux fuel (c :: r') qr.2
      have hda : pdivides res.1 a :=
        pdivides_congr_right (peq_symm hs.2.2) (pdivides_padd (pdivides_pmul_left qr.1 hdb) hdr)
      have hdb' : pdivides res.1 b := pdivides_congr_right hbt_eq hdb
      refine ⟨htr, hda, hdb', ?_⟩
      intro i
      have hbi := hbez i
      have hsi := hs.2.2 i
      have hr_eq : pcoeff qr.2 i = xor (pcoeff a i) (pcoeff (pmul qr.1 (c :: r')) i) := by
        rw [pcoeff_padd] at hsi; rw [hsi]
        cases (pcoeff (pmul qr.1 (c :: r')) i) <;> cases (pcoeff qr.2 i) <;> rfl
      have h1 : peq (pmul res.2.2 qr.2) (padd (pmul res.2.2 a) (pmul (pmul res.2.2 qr.1) b)) := by
        have hrp : peq qr.2 (padd a (pmul qr.1 b)) := fun j => by
          have hj := hs.2.2 j
          rw [pcoeff_padd] at hj ⊢
          rw [hj, pmul_congr_right qr.1 hbt_eq j]
          cases (pcoeff (pmul qr.1 b) j) <;> cases (pcoeff qr.2 j) <;> rfl
        exact peq_trans (pmul_congr_right res.2.2 hrp)
          (peq_trans (pmul_left_distrib _ _ _)
            (padd_congr (peq_refl _) (peq_symm (pmul_assoc _ _ _))))
      have h2 := pmul_right_distrib res.2.1 (pmul res.2.2 qr.1) b i
      rw [hbi, pcoeff_padd, h1 i, pcoeff_padd, pmul_congr_right res.2.1 hbt_eq i,
          pcoeff_padd, h2, pcoeff_padd]
      cases (pcoeff (pmul res.2.1 b) i) <;> cases (pcoeff (pmul res.2.2 a) i) <;>
        cases (pcoeff (pmul (pmul res.2.2 qr.1) b) i) <;> rfl

theorem natToPoly_zero : natToPoly 0 = [] := by simp [natToPoly]

theorem natToPoly_pos {k : Nat} (hk : 0 < k) :
    natToPoly k = (k % 2 == 1) :: natToPoly (k / 2) := by
  cases k with | zero => omega | succ k' => simp [natToPoly]

theorem ptrim_tail {b : Bool} {r : Poly} (hp : ptrim (b :: r) = b :: r) : ptrim r = r := by
  simp only [ptrim] at hp
  cases h : ptrim r with
  | nil =>
    rw [h] at hp
    cases b <;> simp at hp
    exact hp.symm
  | cons c r' =>
    rw [h] at hp
    exact (List.cons.inj hp).2

theorem natToPoly_polyToNat {p : Poly} (hp : ptrim p = p) : natToPoly (polyToNat p) = p := by
  induction p with
  | nil => exact natToPoly_zero
  | cons b r ih =>
    have hr := ptrim_tail hp
    cases r with
    | nil =>
      cases b
      · simp [ptrim] at hp
      · simp [polyToNat, natToPoly_pos (by omega : 0 < 1), natToPoly_zero]
    | cons c r' =>
      have hpos : 0 < polyToNat (c :: r') := by
        by_cases hz : polyToNat (c :: r') = 0
        · have h := ih hr; rw [hz, natToPoly_zero] at h; cases h
        · omega
      change natToPoly ((if b then 1 else 0) + 2 * polyToNat (c :: r')) = b :: c :: r'
      have hgt : 0 < (if b then 1 else 0) + 2 * polyToNat (c :: r') := by
        cases b <;> simp <;> omega
      rw [natToPoly_pos hgt]
      have hmod : (((if b then 1 else 0) + 2 * polyToNat (c :: r')) % 2 == 1) = b := by
        cases b <;> simp <;> omega
      have hdiv : ((if b then 1 else 0) + 2 * polyToNat (c :: r')) / 2 = polyToNat (c :: r') := by
        cases b <;> simp <;> omega
      rw [hmod, hdiv, ih hr]

theorem polyToNat_lt_pow (p : Poly) : polyToNat p < 2 ^ p.length := by
  induction p with
  | nil => simp [polyToNat]
  | cons b r ih =>
    simp only [polyToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem polyToNat_ge_pow {p : Poly} (hp : ptrim p = p) (hne : p ≠ []) :
    2 ^ (p.length - 1) ≤ polyToNat p := by
  induction p with
  | nil => exact absurd rfl hne
  | cons b r ih =>
    cases r with
    | nil =>
      cases b
      · simp [ptrim] at hp
      · simp [polyToNat]
    | cons c r' =>
      have hrt : ptrim (c :: r') = c :: r' := ptrim_tail hp
      have hsub := ih hrt (by intro hc; cases hc)
      change 2 ^ (r'.length + 1) ≤ (if b then 1 else 0) + 2 * polyToNat (c :: r')
      have hsub' : 2 ^ r'.length ≤ polyToNat (c :: r') := by simpa using hsub
      have hp2 : 2 ^ (r'.length + 1) = 2 * 2 ^ r'.length := by rw [Nat.pow_succ, Nat.mul_comm]
      cases b <;> simp <;> omega

theorem allFrom_spec {f : Nat → Bool} {lo count d : Nat}
    (h : allFrom f lo count = true) (hlo : lo ≤ d) (hhi : d < lo + count) : f d = true := by
  induction count generalizing lo with
  | zero => omega
  | succ c ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    by_cases he : d = lo
    · subst he; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem pmod_zero_of_divides {g p : Poly} (hg : ptrim g ≠ []) (h : pdivides g p) :
    pmod p g = [] := by
  rcases h with ⟨q, hq⟩
  have := pmod_eq_of_congr (a1 := p) (a2 := []) (q := q) hg (fun i => by
    rw [pcoeff_padd, pcoeff_nil, Bool.xor_false, hq i, pmul_comm g q i])
  rw [this]
  exact pmod_eq_self hg rfl (by
    simp only [pdeg, ptrim, List.length_nil]
    cases hc : ptrim g with | nil => exact absurd hc hg | cons _ _ => simp)

theorem natToPolyBits_eq : ∀ (fuel n : Nat), n < 2 ^ fuel → natToPolyBits fuel n = natToPoly n
  | 0, n, h => by
    have : n = 0 := by simp at h; omega
    subst this; rw [natToPoly_zero]; rfl
  | fuel + 1, 0, _ => by rw [natToPoly_zero]; rfl
  | fuel + 1, n + 1, h => by
    rw [natToPoly_pos (by omega)]
    change (if (n + 1 == 0) = true then [] else ((n + 1) % 2 == 1) :: natToPolyBits fuel ((n + 1) / 2)) = _
    have hnz : (n + 1 == 0) = false := by simp
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [natToPolyBits_eq fuel ((n + 1) / 2) (by rw [Nat.pow_succ] at h; omega)]

theorem allMonicDeg_spec {f : Poly → Bool} : ∀ {d : Nat} {suf pref : Poly},
    allMonicDeg f d suf = true → pref.length = d → f (pref.reverse ++ suf) = true
  | 0, _, [], h, _ => h
  | d + 1, suf, b :: bs, h, hlen => by
    simp only [allMonicDeg, Bool.and_eq_true] at h
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    cases b
    · exact allMonicDeg_spec h.1 (by simp at hlen; omega)
    · exact allMonicDeg_spec h.2 (by simp at hlen; omega)

theorem ptrim_split_last : ∀ {ft : Poly}, ptrim ft = ft → ft ≠ [] →
    ∃ init : Poly, ft = init ++ [true]
  | [], _, hne => absurd rfl hne
  | [b], ht, _ => by
    cases b
    · simp [ptrim] at ht
    · exact ⟨[], rfl⟩
  | b :: c :: rest, ht, _ => by
    have htail : ptrim (c :: rest) = c :: rest := ptrim_tail ht
    rcases ptrim_split_last htail (by intro h; cases h) with ⟨init, hi⟩
    exact ⟨b :: init, by simp [hi]⟩

/-- If `isIrredBool p m = true`, every divisor `g` of `p` has `pdeg g = 1` or `pdeg g = m + 1`. -/
theorem irred_of_bool {p : Poly} {m : Nat} (hirr : isIrredBool p m = true)
    {g : Poly} (hd : pdivides g p) : pdeg g = 1 ∨ pdeg g = m + 1 := by
  simp only [isIrredBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hirr
  rcases hirr with ⟨⟨hm, hdp⟩, hall⟩
  rcases hd with ⟨q, hq⟩
  have hp_ne : ptrim p ≠ [] := by
    intro hc; simp [pdeg, hc] at hdp
  have hg_ne : ptrim g ≠ [] := by
    intro hc
    have hg0 : peq g [] := fun i => by rw [← pcoeff_ptrim, hc]
    have hp0 : peq p [] := peq_trans hq (pmul_congr hg0 (peq_refl q))
    exact hp_ne (ptrim_nil_of_zero hp0)
  have hq_ne : ptrim q ≠ [] := by
    intro hc
    have hq0 : peq q [] := fun i => by rw [← pcoeff_ptrim, hc]
    have hp0 : peq p [] := peq_trans hq (peq_trans (pmul_congr_right g hq0) (pmul_nil_right g))
    exact hp_ne (ptrim_nil_of_zero hp0)
  have hsum := pdeg_pmul hg_ne hq_ne
  rw [← pdeg_congr hq, hdp] at hsum
  have hdg : 1 ≤ pdeg g := by
    simp only [pdeg]; cases hc : ptrim g with | nil => exact absurd hc hg_ne | cons _ _ => simp
  have hdq : 1 ≤ pdeg q := by
    simp only [pdeg]; cases hc : ptrim q with | nil => exact absurd hc hq_ne | cons _ _ => simp
  have no_small : ∀ f : Poly, ptrim f ≠ [] → pdivides f p → 2 ≤ pdeg f → pdeg f ≤ m / 2 + 1 → False := by
    intro f hf_ne hfd hf2 hfle
    let ft := ptrim f
    have hft_t : ptrim ft = ft := ptrim_idemp f
    have hft_len : ft.length = pdeg f := rfl
    rcases ptrim_split_last hft_t hf_ne with ⟨init, hinit⟩
    have hilen : init.length = pdeg f - 1 := by
      have := congrArg List.length hinit; simp [hft_len] at this; omega
    have hdeg_check := allFrom_spec hall (d := init.length) (by omega) (by omega)
    have hcheck := allMonicDeg_spec (pref := init.reverse) hdeg_check (by simp)
    rw [List.reverse_reverse, ← hinit] at hcheck
    have hmod0 : pmod p ft = [] :=
      pmod_zero_of_divides (by rw [hft_t]; exact hf_ne) (pdivides_congr_left (peq_symm (peq_ptrim f)) hfd)
    simp [hmod0] at hcheck
  by_cases h1 : pdeg g = 1
  · exact Or.inl h1
  · by_cases h2 : pdeg g = m + 1
    · exact Or.inr h2
    · exfalso
      by_cases hle : pdeg g ≤ m / 2 + 1
      · exact no_small g hg_ne ⟨q, hq⟩ (by omega) hle
      · exact no_small q hq_ne ⟨g, peq_trans hq (pmul_comm g q)⟩ (by omega) (by omega)

/-- For irreducible `p` of degree `m`, every nonzero `a` with `pdeg a ≤ m` has an inverse mod `p`. -/
theorem exists_inv_mod {p : Poly} {m : Nat} (hirr : isIrredBool p m = true)
    {a : Poly} (ha_ne : ptrim a ≠ []) (ha_deg : pdeg a ≤ m) :
    pmod (pmul a (pmod (pgcdExt a p).2.1 p)) p = [true] := by
  have hirr' := hirr
  simp only [isIrredBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hirr'
  have hdp : pdeg p = m + 1 := hirr'.1.2
  have hm : m ≥ 1 := hirr'.1.1
  have hp_ne : ptrim p ≠ [] := by intro hc; simp [pdeg, hc] at hdp
  have hs := pgcdExtAux_spec (pdeg p + 1) a p (by omega)
  change let res := pgcdExt a p
    ptrim res.1 = res.1 ∧ pdivides res.1 a ∧ pdivides res.1 p ∧
      peq res.1 (padd (pmul res.2.1 a) (pmul res.2.2 p)) at hs
  rcases hs with ⟨hg_t, hga, hgp, hbez⟩
  have hgle : pdeg (pgcdExt a p).1 ≤ pdeg a := by
    rcases hga with ⟨q, hq⟩
    have hg_ne : ptrim (pgcdExt a p).1 ≠ [] := by
      intro hc
      have h0 : peq (pgcdExt a p).1 [] := fun i => by rw [← pcoeff_ptrim, hc]
      exact ha_ne (ptrim_nil_of_zero (fun i => by rw [hq i, pmul_congr h0 (peq_refl q) i]; rfl))
    have hq_ne : ptrim q ≠ [] := by
      intro hc
      exact ha_ne (ptrim_nil_of_zero (peq_trans hq (peq_trans (pmul_congr_right _ (fun i => by rw [← pcoeff_ptrim, hc])) (pmul_nil_right _))))
    have hd := pdeg_pmul hg_ne hq_ne
    rw [← pdeg_congr hq] at hd
    have hdq : 1 ≤ pdeg q := by
      simp only [pdeg]; cases hc : ptrim q with | nil => exact absurd hc hq_ne | cons _ _ => simp
    omega
  have hg1 : pdeg (pgcdExt a p).1 = 1 := by
    rcases irred_of_bool hirr hgp with h1 | h2
    · exact h1
    · omega
  have hg_eq : (pgcdExt a p).1 = [true] := by
    simp only [pdeg, hg_t] at hg1
    cases h : (pgcdExt a p).1 with
    | nil => rw [h] at hg1; simp at hg1
    | cons b r =>
      rw [h] at hg1 hg_t
      cases r with
      | nil =>
        cases b
        · simp [ptrim] at hg_t
        · rfl
      | cons _ _ => simp at hg1
  rw [pmod_pmul_right a _ p hp_ne, pmod_congr hp_ne (pmul_comm a _)]
  have hcongr : pmod (pmul (pgcdExt a p).2.1 a) p = pmod [true] p := by
    apply pmod_eq_of_congr (q := (pgcdExt a p).2.2) hp_ne
    intro i
    have hi := hbez i
    rw [hg_eq, pcoeff_padd] at hi
    rw [pcoeff_padd, hi]
    cases (pcoeff (pmul (pgcdExt a p).2.1 a) i) <;> cases (pcoeff (pmul (pgcdExt a p).2.2 p) i) <;> rfl
  rw [hcongr]
  exact pmod_eq_self hp_ne rfl (by have : pdeg [true] = 1 := rfl; omega)

end SidonA394031
