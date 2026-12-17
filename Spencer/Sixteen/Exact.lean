module

public import Spencer.Sixteen.Budget
public import Spencer.Sixteen.Intersections
public import Spencer.Sixteen.Rows
public import Spencer.Sixteen.Lower

@[expose] public section

/-! # Exact value seven for the real order-16 discrepancy problem -/
namespace Spencer16
open Finset

theorem good_signings (A : Matrix (Fin 16) (Fin 16) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    286 ≤ (univ.filter fun b : Ω =>
      ∀ i, |∑ j, A i j * (if b j then 1 else -1)| ≤ 7).card :=
  count_of_geometry bounds row_bound A ha

theorem real_upper (A : Matrix (Fin 16) (Fin 16) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    ∃ x : Fin 16 → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ 7 := by
  obtain ⟨b,hb⟩ := card_pos.mp ((by decide : 0 < 286).trans_le (good_signings A ha))
  refine ⟨fun j => if b j then 1 else -1,?_,(mem_filter.mp hb).2⟩
  intro j
  by_cases hj : b j = true <;> simp [hj]

theorem exact_discrepancy :
    (∀ A : Matrix (Fin 16) (Fin 16) ℝ, (∀ i j, |A i j| ≤ 1) →
      ∃ x : Fin 16 → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ 7) ∧
    (∃ A : Matrix (Fin 16) (Fin 16) ℝ, (∀ i j, |A i j| ≤ 1) ∧
      ∀ x : Fin 16 → ℝ, (∀ j, x j = 1 ∨ x j = -1) → ∃ i, 7 ≤ |∑ j, A i j * x j|) :=
  ⟨real_upper, exists_witness⟩

end Spencer16
