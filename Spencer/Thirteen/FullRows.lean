module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push

/-
Copyright 2026 Cogniveo, Inc. and Cogniveo B.V.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Leo (Cogniveo) and contributors, spencer-discrepancy-n13,
revision 5bd490516c4b338a61d623df73db71d8f63b28f0.
Modified by selecting declarations from Challenge, Solution, Counting,
SixFull and SevenFull. Omitted unrelated and conditional statements.
-/

@[expose] public section

/-!
# Counting on the sign cube in dimension 13

Sign words, one- and two-row exclusion counts, and the triple bound for
three rows each pair of which excludes only 40 signings in common.
-/

namespace Spencer13
open Finset Polynomial

/-- The entries of `A` are all `-1`, `0` or `1`. -/
def IsTernary (A : Matrix (Fin 13) (Fin 13) ℤ) : Prop :=
  ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1

/-- The signing named by a word. -/
def signOf (b : Fin 13 → Bool) : Fin 13 → ℤ := fun j => if b j then 1 else -1

/-- The entries of the row `r` are all `-1`, `0` or `1`. -/
def Tern (r : Fin 13 → ℤ) : Prop := ∀ j, r j = -1 ∨ r j = 0 ∨ r j = 1

/-- Number of columns where the signed entry is `+1`. -/
def plus (r : Fin 13 → ℤ) (b : Fin 13 → Bool) : ℕ :=
  (univ.filter fun j => r j * signOf b j = 1).card

/-- Number of nonzero entries of the row. -/
def supp (r : Fin 13 → ℤ) : ℕ := (univ.filter fun j => r j ≠ 0).card

lemma supp_le (r : Fin 13 → ℤ) : supp r ≤ 13 := by
  simpa [supp] using (card_le_univ (univ.filter fun j : Fin 13 => r j ≠ 0))

lemma supp_le_of_zero (r : Fin 13 → ℤ) (j : Fin 13) (hj : r j = 0) : supp r ≤ 12 := by
  have h : (univ.filter fun j : Fin 13 => r j ≠ 0) ⊂ univ := by
    rw [Finset.filter_ssubset]
    exact ⟨j, mem_univ j, by simp [hj]⟩
  have := Finset.card_lt_card h
  simp only [card_univ, Fintype.card_fin] at this
  unfold supp
  omega

lemma plus_le (r : Fin 13 → ℤ) (b : Fin 13 → Bool) : plus r b ≤ 13 := by
  simpa [plus] using (card_le_univ (univ.filter fun j : Fin 13 => r j * signOf b j = 1))

/-- The row sum is `2 * plus - supp`. -/
lemma rowSum_eq_plus (r : Fin 13 → ℤ) (hr : Tern r) (b : Fin 13 → Bool) :
    ∑ j, r j * signOf b j = 2 * (plus r b : ℤ) - supp r := by
  have h : ∀ j, r j * signOf b j =
      2 * (if r j * signOf b j = 1 then (1 : ℤ) else 0) - (if r j ≠ 0 then 1 else 0) := by
    intro j
    rcases hr j with h | h | h <;> cases hb : b j <;> simp [signOf, h, hb]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole, Finset.sum_boole]
  rfl

/-- Generating function of `plus r` over all binary words. -/
lemma genfun (r : Fin 13 → ℤ) (hr : Tern r) :
    ∑ b : Fin 13 → Bool, (X : ℕ[X]) ^ plus r b
      = (2 ^ (13 - supp r) : ℕ) • (1 + X) ^ supp r := by
  have h1 : ∀ b : Fin 13 → Bool, (X : ℕ[X]) ^ plus r b
      = ∏ j, (if r j * (if b j then (1 : ℤ) else -1) = 1 then (X : ℕ[X]) else 1) := by
    intro b
    rw [Finset.prod_ite]
    simp [plus, signOf]
  have h2 : ∀ j, (∑ c : Bool, (if r j * (if c then (1 : ℤ) else -1) = 1 then (X : ℕ[X]) else 1))
      = if r j ≠ 0 then 1 + X else 2 := by
    intro j
    rcases hr j with h | h | h <;> simp [h, add_comm, one_add_one_eq_two]
  have h3 : (univ.filter fun j : Fin 13 => ¬ r j ≠ 0).card = 13 - supp r := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin 13))) (fun j => r j ≠ 0)
    simp only [card_univ, Fintype.card_fin] at this
    unfold supp
    omega
  rw [Finset.sum_congr rfl (fun b _ => h1 b)]
  have h4 := Finset.prod_univ_sum (fun _ : Fin 13 => (univ : Finset Bool))
    (fun j c => (if r j * (if c then (1 : ℤ) else -1) = 1 then (X : ℕ[X]) else 1))
  rw [Fintype.piFinset_univ] at h4
  rw [← h4, Finset.prod_congr rfl (fun j _ => h2 j), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const, h3, nsmul_eq_mul, mul_comm]
  simp [supp]

/-- The number of words with a given `plus` count. -/
lemma card_plus_eq (r : Fin 13 → ℤ) (hr : Tern r) (m : ℕ) :
    (univ.filter fun b : Fin 13 → Bool => plus r b = m).card
      = 2 ^ (13 - supp r) * (supp r).choose m := by
  have h := congrArg (fun p : ℕ[X] => p.coeff m) (genfun r hr)
  simp only [finsetSum_coeff, coeff_X_pow, coeff_smul, coeff_one_add_X_pow, smul_eq_mul,
    Nat.cast_id] at h
  rw [← h, Finset.card_filter]
  exact Finset.sum_congr rfl (fun b _ => by simp [eq_comm])

/-- Words on which the row sum has absolute value at least 7. -/
def badSet (r : Fin 13 → ℤ) : Finset (Fin 13 → Bool) :=
  univ.filter fun b => supp r + 7 ≤ 2 * plus r b ∨ 2 * plus r b + 7 ≤ supp r

/-- The number of bad words for a row with `k` nonzero entries. -/
def W (k : ℕ) : ℕ :=
  ∑ m ∈ range 14, if k + 7 ≤ 2 * m ∨ 2 * m + 7 ≤ k then 2 ^ (13 - k) * k.choose m else 0

lemma card_badSet (r : Fin 13 → ℤ) (hr : Tern r) : (badSet r).card = W (supp r) := by
  have hmaps : ∀ b ∈ badSet r, plus r b ∈ range 14 := by
    intro b _
    have := plus_le r b
    simp only [mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  unfold W
  refine Finset.sum_congr rfl (fun m _ => ?_)
  split_ifs with hc
  · rw [← card_plus_eq r hr m]
    congr 1
    ext b
    simp only [badSet, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [h]; exact hc, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb h
    simp only [badSet, mem_filter, mem_univ, true_and] at hb
    rw [h] at hb
    exact hc hb

lemma W_le_756 (k : ℕ) (hk : k ≤ 13) : W k ≤ 756 := by
  interval_cases k <;> decide

/-- Columns where the rows differ and the signed entry of `r` is `+1`. -/
def pa (r r' : Fin 13 → ℤ) (b : Fin 13 → Bool) : ℕ :=
  (univ.filter fun j => r j ≠ r' j ∧ r j * signOf b j = 1).card

/-- Columns where the rows agree and the signed entry of `r` is `+1`. -/
def pc (r r' : Fin 13 → ℤ) (b : Fin 13 → Bool) : ℕ :=
  (univ.filter fun j => r j = r' j ∧ r j * signOf b j = 1).card

/-- Number of columns where the two rows differ. -/
def dd (r r' : Fin 13 → ℤ) : ℕ := (univ.filter fun j => r j ≠ r' j).card

lemma dd_le (r r' : Fin 13 → ℤ) : dd r r' ≤ 13 := by
  simpa [dd] using (card_le_univ (univ.filter fun j : Fin 13 => r j ≠ r' j))

lemma pa_le (r r' : Fin 13 → ℤ) (b : Fin 13 → Bool) : pa r r' b ≤ 13 := by
  simpa [pa] using
    (card_le_univ (univ.filter fun j : Fin 13 => r j ≠ r' j ∧ r j * signOf b j = 1))

lemma pc_le (r r' : Fin 13 → ℤ) (b : Fin 13 → Bool) : pc r r' b ≤ 13 := by
  simpa [pc] using
    (card_le_univ (univ.filter fun j : Fin 13 => r j = r' j ∧ r j * signOf b j = 1))

lemma pm_of_full (r : Fin 13 → ℤ) (hr : Tern r) (hf : ∀ j, r j ≠ 0) (j : Fin 13) :
    r j = 1 ∨ r j = -1 := by
  rcases hr j with h | h | h
  · exact Or.inr h
  · exact absurd h (hf j)
  · exact Or.inl h

lemma supp_of_full (r : Fin 13 → ℤ) (hf : ∀ j, r j ≠ 0) : supp r = 13 := by
  simp [supp, hf]

lemma plus_eq_pa_add_pc (r r' : Fin 13 → ℤ) (b : Fin 13 → Bool) :
    plus r b = pa r r' b + pc r r' b := by
  simp only [plus, pa, pc, Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h1 : r j = r' j <;> by_cases h2 : r j * signOf b j = 1 <;> simp [h1, h2]

lemma plus'_add_pa (r r' : Fin 13 → ℤ) (h : ∀ j, r j = 1 ∨ r j = -1)
    (h' : ∀ j, r' j = 1 ∨ r' j = -1) (b : Fin 13 → Bool) :
    plus r' b + pa r r' b = dd r r' + pc r r' b := by
  simp only [plus, pa, pc, dd, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rcases h j with h1 | h1 <;> rcases h' j with h2 | h2 <;> cases hb : b j <;>
    simp [signOf, h1, h2, hb]

/-- Two-variable generating function of `(pa, pc)` over all binary words. -/
lemma genfun2 (r r' : Fin 13 → ℤ) (h : ∀ j, r j = 1 ∨ r j = -1)
    (h' : ∀ j, r' j = 1 ∨ r' j = -1) :
    ∑ b : Fin 13 → Bool, (C (X : ℕ[X]) : ℕ[X][X]) ^ pa r r' b * (X : ℕ[X][X]) ^ pc r r' b
      = (1 + C (X : ℕ[X])) ^ dd r r' * (1 + (X : ℕ[X][X])) ^ (13 - dd r r') := by
  have h1 : ∀ b : Fin 13 → Bool,
      (C (X : ℕ[X]) : ℕ[X][X]) ^ pa r r' b * (X : ℕ[X][X]) ^ pc r r' b
      = ∏ j, ((if r j ≠ r' j ∧ r j * (if b j then (1 : ℤ) else -1) = 1
                then (C (X : ℕ[X]) : ℕ[X][X]) else 1)
              * (if r j = r' j ∧ r j * (if b j then (1 : ℤ) else -1) = 1
                then (X : ℕ[X][X]) else 1)) := by
    intro b
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_ite]
    simp [pa, pc, signOf]
  have h2 : ∀ j, (∑ c : Bool,
      ((if r j ≠ r' j ∧ r j * (if c then (1 : ℤ) else -1) = 1
                then (C (X : ℕ[X]) : ℕ[X][X]) else 1)
              * (if r j = r' j ∧ r j * (if c then (1 : ℤ) else -1) = 1
                then (X : ℕ[X][X]) else 1)))
      = if r j ≠ r' j then 1 + C (X : ℕ[X]) else 1 + (X : ℕ[X][X]) := by
    intro j
    by_cases hd : r j = r' j
    · rcases h j with h1 | h1 <;> simp [← hd, h1, add_comm]
    · rcases h j with h1 | h1 <;> rcases h' j with h2 | h2 <;>
        first | exact absurd (h1.trans h2.symm) hd | simp [h1, h2, add_comm]
  have h3 : (univ.filter fun j : Fin 13 => ¬ r j ≠ r' j).card = 13 - dd r r' := by
    have := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (Fin 13))) (fun j => r j ≠ r' j)
    simp only [card_univ, Fintype.card_fin] at this
    unfold dd
    omega
  rw [Finset.sum_congr rfl (fun b _ => h1 b)]
  have h4 := Finset.prod_univ_sum (fun _ : Fin 13 => (univ : Finset Bool))
    (fun j c => ((if r j ≠ r' j ∧ r j * (if c then (1 : ℤ) else -1) = 1
                then (C (X : ℕ[X]) : ℕ[X][X]) else 1)
              * (if r j = r' j ∧ r j * (if c then (1 : ℤ) else -1) = 1
                then (X : ℕ[X][X]) else 1)))
  rw [Fintype.piFinset_univ] at h4
  rw [← h4, Finset.prod_congr rfl (fun j _ => h2 j), Finset.prod_ite, Finset.prod_const,
    Finset.prod_const, h3]
  rfl

lemma coeff_term (p q a c : ℕ) :
    (((C (X : ℕ[X]) : ℕ[X][X]) ^ p * (X : ℕ[X][X]) ^ q).coeff c).coeff a
      = if p = a ∧ q = c then 1 else 0 := by
  rw [← C_pow, coeff_C_mul, coeff_X_pow]
  by_cases h1 : c = q <;> by_cases h2 : a = p <;> simp [h1, h2, coeff_X_pow] <;> omega

/-- The number of words with given `pa` and `pc` counts. -/
lemma card_pa_pc (r r' : Fin 13 → ℤ) (h : ∀ j, r j = 1 ∨ r j = -1)
    (h' : ∀ j, r' j = 1 ∨ r' j = -1) (a c : ℕ) :
    (univ.filter fun b : Fin 13 → Bool => pa r r' b = a ∧ pc r r' b = c).card
      = (dd r r').choose a * (13 - dd r r').choose c := by
  have hg := congrArg (fun p : ℕ[X][X] => (p.coeff c).coeff a) (genfun2 r r' h h')
  simp only [finsetSum_coeff, coeff_term] at hg
  rw [Finset.card_filter, hg]
  have e : (1 + C (X : ℕ[X]) : ℕ[X][X]) = C (1 + X) := by simp
  rw [e, ← C_pow, coeff_C_mul, coeff_one_add_X_pow, ← C_eq_natCast, coeff_mul_C,
    coeff_one_add_X_pow]
  simp

/-- Number of words bad for both of two full rows whose words are at distance `d`. -/
def V (d : ℕ) : ℕ :=
  ∑ a ∈ range 14, ∑ c ∈ range 14,
    if (13 + 7 ≤ 2 * (a + c) ∨ 2 * (a + c) + 7 ≤ 13) ∧
        (13 + 7 ≤ 2 * (d + c - a) ∨ 2 * (d + c - a) + 7 ≤ 13)
    then d.choose a * (13 - d).choose c else 0

lemma card_inter_badSet (r r' : Fin 13 → ℤ) (hr : Tern r) (hr' : Tern r')
    (hf : ∀ j, r j ≠ 0) (hf' : ∀ j, r' j ≠ 0) :
    (badSet r ∩ badSet r').card = V (dd r r') := by
  have hp := pm_of_full r hr hf
  have hp' := pm_of_full r' hr' hf'
  have hmaps : ∀ b ∈ badSet r ∩ badSet r',
      (pa r r' b, pc r r' b) ∈ range 14 ×ˢ range 14 := by
    intro b _
    have := pa_le r r' b
    have := pc_le r r' b
    simp only [mem_product, mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  unfold V
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
  have key : ∀ b : Fin 13 → Bool, pa r r' b = a → pc r r' b = c →
      (b ∈ badSet r ∩ badSet r' ↔
        ((13 + 7 ≤ 2 * (a + c) ∨ 2 * (a + c) + 7 ≤ 13) ∧
        (13 + 7 ≤ 2 * (dd r r' + c - a) ∨ 2 * (dd r r' + c - a) + 7 ≤ 13))) := by
    intro b ha hc
    have e1 := plus_eq_pa_add_pc r r' b
    have e2 := plus'_add_pa r r' hp hp' b
    simp only [mem_inter, badSet, mem_filter, mem_univ, true_and, supp_of_full r hf,
      supp_of_full r' hf']
    have e3 : plus r b = a + c := by omega
    have e4 : plus r' b = dd r r' + c - a := by omega
    rw [e3, e4]
  split_ifs with hc
  · rw [← card_pa_pc r r' hp hp' a c]
    congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(key b h.1 h.2).2 hc, h⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b hb h
    simp only [Prod.mk.injEq] at h
    exact hc ((key b h.1 h.2).1 hb)

/-! ### Rows with entries `±1` and the columns where a word disagrees with them -/

/-- All entries of the row are `1` or `-1`. -/
def PM (s : Fin 13 → ℤ) : Prop := ∀ j, s j = 1 ∨ s j = -1

lemma PM.neg {s : Fin 13 → ℤ} (h : PM s) : PM (-s) := by
  intro j
  rcases h j with h | h <;> simp [h]

lemma PM.ne_zero {s : Fin 13 → ℤ} (h : PM s) : ∀ j, s j ≠ 0 := by
  intro j
  rcases h j with h | h <;> simp [h]

lemma PM.tern {s : Fin 13 → ℤ} (h : PM s) : Tern s := by
  intro j
  rcases h j with h | h <;> simp [h]

/-- Columns where the signed entry of `s` under the word `b` is not `+1`. -/
def far (s : Fin 13 → ℤ) (b : Fin 13 → Bool) : Finset (Fin 13) :=
  univ.filter fun j => ¬ (s j * signOf b j = 1)

lemma plus_add_far (s : Fin 13 → ℤ) (b : Fin 13 → Bool) :
    plus s b + (far s b).card = 13 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 13))) (fun j => s j * signOf b j = 1)
  simp only [card_univ, Fintype.card_fin] at h
  exact h

lemma far_neg_card (s : Fin 13 → ℤ) (hs : PM s) (b : Fin 13 → Bool) :
    (far (-s) b).card = plus s b := by
  unfold far plus
  congr 1
  ext j
  simp only [mem_filter, mem_univ, true_and, Pi.neg_apply]
  rcases hs j with h | h <;> cases hb : b j <;> simp [signOf, h, hb]

/-- For a `±1` row, a word is bad exactly when it is within 3 of the row or of its negative. -/
lemma mem_badSet_iff (r : Fin 13 → ℤ) (hr : PM r) (b : Fin 13 → Bool) :
    b ∈ badSet r ↔ (far r b).card ≤ 3 ∨ (far (-r) b).card ≤ 3 := by
  have h1 := plus_add_far r b
  rw [far_neg_card r hr b]
  simp only [badSet, mem_filter, mem_univ, true_and, supp_of_full r hr.ne_zero]
  omega

lemma dd_neg_right (s t : Fin 13 → ℤ) (hs : PM s) (ht : PM t) :
    dd s (-t) + dd s t = 13 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 13))) (fun j => s j ≠ t j)
  simp only [card_univ, Fintype.card_fin] at h
  have e : (univ.filter fun j => s j ≠ (-t) j) = univ.filter fun j => ¬ (s j ≠ t j) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Pi.neg_apply]
    rcases hs j with h | h <;> rcases ht j with h' | h' <;> simp [h, h']
  unfold dd
  rw [e]
  omega

lemma dd_neg_left (s t : Fin 13 → ℤ) (hs : PM s) (ht : PM t) :
    dd (-s) t + dd s t = 13 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin 13))) (fun j => s j ≠ t j)
  simp only [card_univ, Fintype.card_fin] at h
  have e : (univ.filter fun j => (-s) j ≠ t j) = univ.filter fun j => ¬ (s j ≠ t j) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, Pi.neg_apply]
    rcases hs j with h | h <;> rcases ht j with h' | h' <;> simp [h, h']
  unfold dd
  rw [e]
  omega

/-- Negating either row keeps a distance in `5..8` in `5..8`. -/
lemma mid_of (r t s u : Fin 13 → ℤ) (hr : PM r) (ht : PM t)
    (h : 5 ≤ dd r t ∧ dd r t ≤ 8) (hs : s = r ∨ s = -r) (hu : u = t ∨ u = -t) :
    5 ≤ dd s u ∧ dd s u ≤ 8 := by
  have a1 := dd_neg_right r t hr ht
  have a2 := dd_neg_left r t hr ht
  have a3 := dd_neg_right (-r) t hr.neg ht
  rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;> omega

/-- Where two `±1` rows differ, exactly one of them disagrees with the word. -/
lemma dd_add_inter (s t : Fin 13 → ℤ) (hs : PM s) (ht : PM t) (b : Fin 13 → Bool) :
    dd s t + 2 * (far s b ∩ far t b).card ≤ (far s b).card + (far t b).card := by
  have hsub : (univ.filter fun j => s j ≠ t j) ⊆
      (far s b ∪ far t b) \ (far s b ∩ far t b) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and, far, mem_sdiff, mem_union, mem_inter] at hj ⊢
    rcases hs j with h | h <;> rcases ht j with h' | h' <;> cases hb : b j <;>
      simp [signOf, h, h', hb] at hj ⊢
  have h1 := Finset.card_le_card hsub
  have hi : far s b ∩ far t b ⊆ far s b ∪ far t b :=
    fun j hj => mem_union_left _ (mem_of_mem_inter_left hj)
  rw [Finset.card_sdiff_of_subset hi] at h1
  have h2 := Finset.card_le_card hi
  have h3 := Finset.card_union_add_card_inter (far s b) (far t b)
  unfold dd
  omega

/-- Three `±1` rows pairwise at distance at least 5 have at most one word within 3 of all. -/
lemma unique_near (s1 s2 s3 : Fin 13 → ℤ) (p1 : PM s1) (p2 : PM s2) (p3 : PM s3)
    (m12 : 5 ≤ dd s1 s2) (m13 : 5 ≤ dd s1 s3) (m23 : 5 ≤ dd s2 s3)
    (b b' : Fin 13 → Bool)
    (n1 : (far s1 b).card ≤ 3) (n2 : (far s2 b).card ≤ 3) (n3 : (far s3 b).card ≤ 3)
    (n1' : (far s1 b').card ≤ 3) (n2' : (far s2 b').card ≤ 3) (n3' : (far s3 b').card ≤ 3) :
    b = b' := by
  have dis : ∀ (s t : Fin 13 → ℤ) (c : Fin 13 → Bool), PM s → PM t → 5 ≤ dd s t →
      (far s c).card ≤ 3 → (far t c).card ≤ 3 → ∀ j, j ∈ far s c → j ∈ far t c → False := by
    intro s t c hs ht hd h1 h2 j hj1 hj2
    have h := dd_add_inter s t hs ht c
    have : 0 < (far s c ∩ far t c).card := card_pos.2 ⟨j, mem_inter.2 ⟨hj1, hj2⟩⟩
    omega
  funext j
  by_contra hne
  have key : ∀ s : Fin 13 → ℤ, PM s → j ∈ far s b ∨ j ∈ far s b' := by
    intro s hs
    simp only [far, mem_filter, mem_univ, true_and]
    rcases hs j with h | h <;> cases hb : b j <;> cases hb' : b' j <;>
      simp_all [signOf]
  rcases key s1 p1 with a1 | a1 <;> rcases key s2 p2 with a2 | a2 <;>
    rcases key s3 p3 with a3 | a3 <;>
    first
    | exact dis s1 s2 b p1 p2 m12 n1 n2 j a1 a2
    | exact dis s1 s3 b p1 p3 m13 n1 n3 j a1 a3
    | exact dis s2 s3 b p2 p3 m23 n2 n3 j a2 a3
    | exact dis s1 s2 b' p1 p2 m12 n1' n2' j a1 a2
    | exact dis s1 s3 b' p1 p3 m13 n1' n3' j a1 a3
    | exact dis s2 s3 b' p2 p3 m23 n2' n3' j a2 a3

/-- The orientation of a second row is forced by the orientation of the first. -/
lemma near_of_bad (s1 s2 : Fin 13 → ℤ) (p1 : PM s1) (p2 : PM s2) (b b' : Fin 13 → Bool)
    (n1 : (far s1 b).card ≤ 3) (n1' : (far s1 b').card ≤ 3) (n2 : (far s2 b).card ≤ 3)
    (h : (far s2 b').card ≤ 3 ∨ (far (-s2) b').card ≤ 3) : (far s2 b').card ≤ 3 := by
  rcases h with h | h
  · exact h
  · have a1 := dd_add_inter s1 s2 p1 p2 b
    have a2 := dd_add_inter s1 (-s2) p1 p2.neg b'
    have a3 := dd_neg_right s1 s2 p1 p2
    omega

lemma bad_of (r s : Fin 13 → ℤ) (hr : PM r) (hs : s = r ∨ s = -r) (b : Fin 13 → Bool)
    (hb : b ∈ badSet r) : (far s b).card ≤ 3 ∨ (far (-s) b).card ≤ 3 := by
  have h := (mem_badSet_iff r hr b).1 hb
  rcases hs with rfl | rfl
  · exact h
  · rw [neg_neg]
    exact h.symm

/-- **Triple overlap.** Three `±1` rows pairwise at distance `5..8` share at most two bad
words. -/
theorem card_inter3_le_two (r1 r2 r3 : Fin 13 → ℤ) (p1 : PM r1) (p2 : PM r2) (p3 : PM r3)
    (m12 : 5 ≤ dd r1 r2 ∧ dd r1 r2 ≤ 8) (m13 : 5 ≤ dd r1 r3 ∧ dd r1 r3 ≤ 8)
    (m23 : 5 ≤ dd r2 r3 ∧ dd r2 r3 ≤ 8) :
    (badSet r1 ∩ badSet r2 ∩ badSet r3).card ≤ 2 := by
  have hinj : Set.InjOn (fun b : Fin 13 → Bool => decide ((far r1 b).card ≤ 3))
      (↑(badSet r1 ∩ badSet r2 ∩ badSet r3) : Set (Fin 13 → Bool)) := by
    intro b hb b' hb' heq
    simp only [coe_inter, Set.mem_inter_iff, mem_coe] at hb hb'
    obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hb
    obtain ⟨⟨hb1', hb2'⟩, hb3'⟩ := hb'
    have heq' : (far r1 b).card ≤ 3 ↔ (far r1 b').card ≤ 3 := by simpa using heq
    obtain ⟨s1, o1, n1, n1'⟩ : ∃ s1, (s1 = r1 ∨ s1 = -r1) ∧
        (far s1 b).card ≤ 3 ∧ (far s1 b').card ≤ 3 := by
      by_cases hc : (far r1 b).card ≤ 3
      · exact ⟨r1, Or.inl rfl, hc, heq'.1 hc⟩
      · have hc' : ¬ (far r1 b').card ≤ 3 := fun h => hc (heq'.2 h)
        refine ⟨-r1, Or.inr rfl, ?_, ?_⟩
        · exact ((mem_badSet_iff r1 p1 b).1 hb1).resolve_left hc
        · exact ((mem_badSet_iff r1 p1 b').1 hb1').resolve_left hc'
    obtain ⟨s2, o2, n2⟩ : ∃ s2, (s2 = r2 ∨ s2 = -r2) ∧ (far s2 b).card ≤ 3 := by
      rcases (mem_badSet_iff r2 p2 b).1 hb2 with h | h
      · exact ⟨r2, Or.inl rfl, h⟩
      · exact ⟨-r2, Or.inr rfl, h⟩
    obtain ⟨s3, o3, n3⟩ : ∃ s3, (s3 = r3 ∨ s3 = -r3) ∧ (far s3 b).card ≤ 3 := by
      rcases (mem_badSet_iff r3 p3 b).1 hb3 with h | h
      · exact ⟨r3, Or.inl rfl, h⟩
      · exact ⟨-r3, Or.inr rfl, h⟩
    have q1 : PM s1 := by rcases o1 with rfl | rfl; exacts [p1, p1.neg]
    have q2 : PM s2 := by rcases o2 with rfl | rfl; exacts [p2, p2.neg]
    have q3 : PM s3 := by rcases o3 with rfl | rfl; exacts [p3, p3.neg]
    have n2' := near_of_bad s1 s2 q1 q2 b b' n1 n1' n2 (bad_of r2 s2 p2 o2 b' hb2')
    have n3' := near_of_bad s1 s3 q1 q3 b b' n1 n1' n3 (bad_of r3 s3 p3 o3 b' hb3')
    exact unique_near s1 s2 s3 q1 q2 q3 (mid_of r1 r2 s1 s2 p1 p2 m12 o1 o2).1
      (mid_of r1 r3 s1 s3 p1 p3 m13 o1 o3).1 (mid_of r2 r3 s2 s3 p2 p3 m23 o2 o3).1
      b b' n1 n2 n3 n1' n2' n3'
  have h := Finset.card_le_card_of_injOn (t := (univ : Finset Bool)) _
    (fun _ _ => mem_univ _) hinj
  simpa using h

/-! ### Union bounds for families of sets of words -/

/-- Words lying in every `B i`, `i ∈ T`. -/
def cap (B : Fin 13 → Finset (Fin 13 → Bool)) (T : Finset (Fin 13)) :
    Finset (Fin 13 → Bool) :=
  univ.filter fun b => ∀ i ∈ T, b ∈ B i

/-- Double counting: sets of `k` members of `F` all containing `b`, summed over `b`. -/
lemma sum_choose (B : Fin 13 → Finset (Fin 13 → Bool)) (F : Finset (Fin 13)) (k : ℕ) :
    ∑ b : Fin 13 → Bool, ((F.filter fun i => b ∈ B i).card).choose k
      = ∑ T ∈ F.powersetCard k, (cap B T).card := by
  have h : ∀ b : Fin 13 → Bool, ((F.filter fun i => b ∈ B i).card).choose k
      = ∑ T ∈ F.powersetCard k, if (∀ i ∈ T, b ∈ B i) then 1 else 0 := by
    intro b
    rw [← Finset.card_powersetCard, ← Finset.card_filter]
    congr 1
    ext T
    simp only [mem_powersetCard, mem_filter, Finset.subset_iff]
    constructor
    · exact fun h => ⟨⟨fun i hi => (h.1 hi).1, h.2⟩, fun i hi => (h.1 hi).2⟩
    · exact fun h => ⟨fun i hi => ⟨h.1.1 hi, h.2 i hi⟩, h.1.2⟩
  rw [Finset.sum_congr rfl (fun b _ => h b), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [cap, Finset.card_filter]

lemma V_small (d : ℕ) (hd : d ≤ 13) (h : V d < 136) : 5 ≤ d ∧ d ≤ 8 ∧ V d = 40 := by
  interval_cases d <;>
    first
    | exact ⟨by norm_num, by norm_num, by decide +kernel⟩
    | exact absurd h (by decide +kernel)

lemma card_badSet_full_le (r : Fin 13 → ℤ) (hr : Tern r) : (badSet r).card ≤ 756 := by
  rw [card_badSet r hr]
  exact W_le_756 _ (supp_le _)

end Spencer13
