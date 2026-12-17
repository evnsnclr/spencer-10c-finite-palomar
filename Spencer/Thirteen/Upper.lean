module

public import Spencer.Thirteen.Budget
public import Spencer.Thirteen.SortedRow

@[expose] public section

/-!
# The order-13 real upper bound

Each row either excludes at most 590 signings or its excluded set lies
inside the bad set of an integer sign row. Leo's full-row intersection
proof, with the new exceptional budget, bounds the union by 8120.
-/

namespace Spencer.Thirteen
open Finset Spencer.Suffix Spencer13

theorem mask_pm (a : Fin 13 → ℝ) : PM (mask a 0) := by
  intro j
  simp only [mask, Nat.not_lt_zero, ↓reduceIte, orient]
  split <;> simp

theorem classify (a : Fin 13 → ℝ) (ha : ∀ j, |a j| ≤ 1) :
    bad a 6 ⊆ badSet (mask a 0) ∨ (bad a 6).card ≤ 590 := by
  rcases sorted_row (sorted_weights ha) with hball | hsmall
  · left
    intro b hb
    have hp := mask_pm a
    have hd : 7 ≤ |∑ j, mask a 0 j * signOf b j| :=
      bad_mask (k := 0) (fun c hc => by rw [List.drop_zero]; exact hball c hc) b hb
    rw [rowSum_eq_plus _ hp.tern b] at hd
    simp only [badSet, mem_filter, mem_univ, true_and]
    rcases le_abs.mp hd with h | h <;> omega
  · right
    have := bad_le_twice a 6
    omega

/-- Cardinality budget including zero and one full row. -/
theorem all_budgets (M : Matrix (Fin 13) (Fin 13) ℤ) (hM : ∀ i, PM (M i)) (F : Finset (Fin 13)) :
    (F.biUnion fun i => badSet (M i)).card + 590 * (13 - F.card) ≤ 8120 := by
  by_cases hF : 2 ≤ F.card
  · exact real_full_budget M (fun i => (hM i).tern) F (fun i _ => (hM i).ne_zero) hF
  · have h1 : (F.biUnion fun i => badSet (M i)).card ≤ ∑ i ∈ F, (badSet (M i)).card :=
      card_biUnion_le
    have h2 : ∑ i ∈ F, (badSet (M i)).card ≤ F.card • 756 :=
      sum_le_card_nsmul _ _ _ (fun i _ => card_badSet_full_le _ (hM i).tern)
    rw [smul_eq_mul] at h2
    omega

theorem excluded_union (A : Matrix (Fin 13) (Fin 13) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    (univ.biUnion fun i => bad (A i) 6).card ≤ 8120 := by
  classical
  let M : Matrix (Fin 13) (Fin 13) ℤ := Matrix.of fun i => mask (A i) 0
  let F := univ.filter fun i => bad (A i) 6 ⊆ badSet (M i)
  let G := univ \ F
  have hF := all_budgets M (fun i => mask_pm (A i)) F
  have hG : (G.biUnion fun i => bad (A i) 6).card ≤ 590 * (13 - F.card) := by
    have hs : ∑ i ∈ G, (bad (A i) 6).card ≤ G.card • 590 := by
      refine sum_le_card_nsmul _ _ _ (fun i hi => ?_)
      apply (classify (A i) (ha i)).resolve_left
      exact fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    have hc : G.card = 13 - F.card := by
      rw [show G = univ \ F from rfl, card_sdiff_of_subset (subset_univ _)]
      simp
    rw [smul_eq_mul, hc, Nat.mul_comm] at hs
    exact Finset.card_biUnion_le.trans hs
  have hsub : (univ.biUnion fun i => bad (A i) 6) ⊆
      (F.biUnion fun i => badSet (M i)) ∪ (G.biUnion fun i => bad (A i) 6) := by
    intro b hb
    obtain ⟨i, _, hbi⟩ := mem_biUnion.mp hb
    by_cases hi : i ∈ F
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i, hi, (mem_filter.mp hi).2 hbi⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨mem_univ _, hi⟩, hbi⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- There are at least 72 distinct signings, counting opposite ones separately. -/
theorem seventy_two_good (A : Matrix (Fin 13) (Fin 13) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    72 ≤ (univ.filter fun b : Fin 13 → Bool =>
      ∀ i, |∑ j, A i j * (if b j then 1 else -1)| ≤ 6).card := by
  let U := univ.biUnion fun i => bad (A i) 6
  have hU : U.card ≤ 8120 := excluded_union A ha
  have hsub : (univ \ U) ⊆ (univ.filter fun b : Fin 13 → Bool =>
      ∀ i, |∑ j, A i j * (if b j then 1 else -1)| ≤ 6) := by
    intro b hb
    refine mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
    by_contra! hi
    apply (mem_sdiff.mp hb).2
    refine mem_biUnion.mpr ⟨i, mem_univ _, mem_bad.mpr ?_⟩
    simpa only [wt, word, sgn, apply_ite Int.cast, Int.cast_one, Int.cast_neg] using hi
  apply le_trans _ (card_le_card hsub)
  rw [card_sdiff_of_subset (subset_univ _)]
  have hsize : (univ : Finset (Fin 13 → Bool)).card = 8192 := by simp
  omega

/-- Every real matrix in [-1,1]^(13×13) has discrepancy at most six. -/
theorem real_upper (A : Matrix (Fin 13) (Fin 13) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    ∃ x : Fin 13 → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ 6 := by
  obtain ⟨b, hb⟩ := card_pos.mp ((by decide : 0 < 72).trans_le (seventy_two_good A ha))
  refine ⟨fun j => if b j then 1 else -1, ?_, (mem_filter.mp hb).2⟩
  intro j
  by_cases h : b j = true <;> simp [h]

end Spencer.Thirteen

