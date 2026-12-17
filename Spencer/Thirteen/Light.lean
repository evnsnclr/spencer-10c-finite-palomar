module

public import Spencer.Thirteen.FullRows

/-
Copyright 2026 Cogniveo, Inc. and Cogniveo B.V.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
Adapted from Leo (Cogniveo) and contributors, spencer-discrepancy-n13,
revision 5bd490516c4b338a61d623df73db71d8f63b28f0.
Modified imports and combined BonferroniAny with LightBudget.
-/

@[expose] public section

namespace Spencer13

open Finset

/-- Pointwise form: `C(m,2) + 1 ≤ m + C(m,3)` for every positive `m`. -/
lemma choose_two_succ_le (m : ℕ) :
    (m + 1).choose 2 + 1 ≤ (m + 1) + (m + 1).choose 3 := by
  induction m with
  | zero => decide
  | succ n ih =>
    have h2 : (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
      Nat.choose_succ_succ (n + 1) 1
    have h3 : (n + 1 + 1).choose 3 = (n + 1).choose 2 + (n + 1).choose 3 :=
      Nat.choose_succ_succ (n + 1) 2
    have h1 : (n + 1).choose 1 = n + 1 := Nat.choose_one_right (n + 1)
    omega

/-- Third Bonferroni inequality for any family of sets. -/
theorem bonferroni_any (B : Fin 13 → Finset (Fin 13 → Bool)) (F : Finset (Fin 13)) :
    (F.biUnion B).card + ∑ T ∈ F.powersetCard 2, (cap B T).card
      ≤ ∑ T ∈ F.powersetCard 1, (cap B T).card + ∑ T ∈ F.powersetCard 3, (cap B T).card := by
  rw [← sum_choose, ← sum_choose, ← sum_choose]
  have h0 : (F.biUnion B).card = ∑ b : Fin 13 → Bool, if b ∈ F.biUnion B then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext b
    simp
  rw [h0, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun b _ => ?_)
  have hpos : b ∈ F.biUnion B → 0 < (F.filter fun i => b ∈ B i).card := by
    intro hb
    obtain ⟨i, hi, hbi⟩ := mem_biUnion.1 hb
    exact card_pos.2 ⟨i, mem_filter.2 ⟨hi, hbi⟩⟩
  generalize (F.filter fun i => b ∈ B i).card = m at hpos
  rw [Nat.choose_one_right]
  rcases m with _ | n
  · split_ifs with hb
    · exact absurd (hpos hb) (lt_irrefl 0)
    · simp
  · have := choose_two_succ_le n
    split_ifs with hb <;> omega

theorem light_budget_any (A : Matrix (Fin 13) (Fin 13) ℤ) (hA : IsTernary A)
    (F : Finset (Fin 13)) (hfull : ∀ i ∈ F, ∀ j, A i j ≠ 0)
    (hsmall : ∀ c ∈ F, ∀ p ∈ F, p ≠ c → (badSet (A p) ∩ badSet (A c)).card < 136) :
    (F.biUnion fun i => badSet (A i)).card + 40 * Nat.choose F.card 2 ≤ 756 * F.card + 2 * Nat.choose F.card 3 := by
  have hpm : ∀ i ∈ F, PM (A i) := fun i hi => pm_of_full (A i) (hA i) (hfull i hi)
  have hpair : ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      (5 ≤ dd (A x) (A y) ∧ dd (A x) (A y) ≤ 8) ∧
        (badSet (A x) ∩ badSet (A y)).card = 40 := by
    intro x hx y hy hxy
    have h := hsmall y hy x hx hxy
    have e := card_inter_badSet (A x) (A y) (hA x) (hA y) (hfull x hx) (hfull y hy)
    rw [e] at h ⊢
    have := V_small _ (dd_le (A x) (A y)) h
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  have hb := bonferroni_any (fun i => badSet (A i)) F
  have h1 : ∑ T ∈ F.powersetCard 1, (cap (fun i => badSet (A i)) T).card
      ≤ (F.powersetCard 1).card • 756 := by
    refine Finset.sum_le_card_nsmul _ _ _ (fun T hT => ?_)
    obtain ⟨hTF, hT1⟩ := mem_powersetCard.1 hT
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hT1
    refine (Finset.card_le_card ?_).trans (card_badSet_full_le (A i) (hA i))
    intro b hb
    simp only [cap, mem_filter, mem_univ, true_and] at hb
    exact hb i (mem_singleton_self i)
  have h3 : ∑ T ∈ F.powersetCard 3, (cap (fun i => badSet (A i)) T).card
      ≤ (F.powersetCard 3).card • 2 := by
    refine Finset.sum_le_card_nsmul _ _ _ (fun T hT => ?_)
    obtain ⟨hTF, hT3⟩ := mem_powersetCard.1 hT
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hT3
    have hx : x ∈ F := hTF (by simp)
    have hy : y ∈ F := hTF (by simp)
    have hz : z ∈ F := hTF (by simp)
    refine (Finset.card_le_card ?_).trans
      (card_inter3_le_two (A x) (A y) (A z) (hpm x hx) (hpm y hy) (hpm z hz)
        (hpair x hx y hy hxy).1 (hpair x hx z hz hxz).1 (hpair y hy z hz hyz).1)
    intro b hb
    simp only [cap, mem_filter, mem_univ, true_and] at hb
    simp only [mem_inter]
    exact ⟨⟨hb x (by simp), hb y (by simp)⟩, hb z (by simp)⟩
  have h2 : (F.powersetCard 2).card • 40
      ≤ ∑ T ∈ F.powersetCard 2, (cap (fun i => badSet (A i)) T).card := by
    refine Finset.card_nsmul_le_sum _ _ _ (fun T hT => ?_)
    obtain ⟨hTF, hT2⟩ := mem_powersetCard.1 hT
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hT2
    have hx : x ∈ F := hTF (by simp)
    have hy : y ∈ F := hTF (by simp)
    rw [← (hpair x hx y hy hxy).2]
    refine Finset.card_le_card ?_
    intro b hb
    simp only [mem_inter] at hb
    simp only [cap, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rintro i (rfl | rfl)
    · exact hb.1
    · exact hb.2
  simp only [Finset.card_powersetCard] at h1 h2 h3
  simp only [Nat.choose_one_right, smul_eq_mul] at h1 h2 h3
  omega

end Spencer13
