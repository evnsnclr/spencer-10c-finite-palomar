module

public import Spencer.Normalize
public import Spencer.Thirteen.Certificate

@[expose] public section

/-!
# Real row dichotomy in dimension 13

A sorted positive tail lies in the radius-three ball, or has cardinality
at most 295. All comparisons are strict at the threshold.
-/

namespace Spencer.Thirteen
open Spencer.Suffix

theorem sorted_row {w : Fin 13 → ℝ} (hw : Sorted w) :
    (∀ b ∈ positive w 6, 7 ≤ (List.ofFn (word b)).sum) ∨ (positive w 6).card ≤ 295 := by
  have single (b : Fin 13 → Bool) (hb : b ∈ positive w 6) : high 6 (List.ofFn (word b)) = true :=
    hw.test _ (by decide) (by norm_num; exact mem_positive.mp hb)
  have missing (b : Fin 13 → Bool) (hb : b ∈ positive w 6)
      (z : Fin 13 → ℤ) (hz : ¬6 < wt w z) : pass (List.ofFn (word b)) z = true := by
    rw [pass, minus_ofFn]
    refine hw.test _ (by decide) ?_
    rw [wt_sub]
    norm_num
    linarith [mem_positive.mp hb]
  have present (b : Fin 13 → Bool) (hb : b ∈ positive w 6)
      (z : Fin 13 → ℤ) (hz : 6 < wt w z) : joint (List.ofFn (word b)) z = true := by
    rw [joint, plus_ofFn]
    refine hw.test _ (by decide) ?_
    rw [wt_add]
    norm_num
    linarith [mem_positive.mp hb]
  by_cases h₁ : 6 < wt w H₁
  · right
    refine (card_of_test check₁ ?_).trans (by rw [cert₁]; decide)
    intro b hb
    simp only [check₁, single b hb, present b hb H₁ h₁, Bool.and_self]
  by_cases h₂ : 6 < wt w H₂
  · right
    refine (card_of_test check₂ ?_).trans (by rw [cert₂]; decide)
    intro b hb
    simp only [check₂, single b hb, missing b hb H₁ h₁, present b hb H₂ h₂, Bool.and_self]
  by_cases h₃ : 6 < wt w H₃
  · right
    refine (card_of_test check₃ ?_).trans (by rw [cert₃]; decide)
    intro b hb
    simp only [check₃, single b hb, missing b hb H₁ h₁, missing b hb H₂ h₂,
      present b hb H₃ h₃, Bool.and_self]
  by_cases h₄ : 6 < wt w H₄
  · right
    refine (card_of_test check₄ ?_).trans (by rw [cert₄])
    intro b hb
    simp only [check₄, single b hb, missing b hb H₁ h₁, missing b hb H₂ h₂,
      missing b hb H₃ h₃, present b hb H₄ h₄, Bool.and_self]
  left
  intro b hb
  have hx := test_false cert₀ b
  rw [escapes, single b hb, missing b hb H₄ h₄, Bool.true_and, Bool.true_and] at hx
  simpa only [decide_eq_false_iff_not, not_lt] using hx

end Spencer.Thirteen

