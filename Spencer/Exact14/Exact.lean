module

public import Spencer.Exact14.Upper
public import Spencer.Exact14.Triples
public import Spencer.Exact14.Lower

@[expose] public section

/-! # Exact worst-case discrepancy of real square matrices in order fourteen -/
set_option autoImplicit false
namespace Spencer.Exact14
open Finset

theorem seventy_four (A : Matrix (Fin 14) (Fin 14) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    74 ≤ (univ.filter fun b : Cube =>
      ∀ i, |∑ j, A i j * (if b j then 1 else -1)| ≤ 6).card :=
  seventy_four_of_triples triple A ha

theorem real_upper (A : Matrix (Fin 14) (Fin 14) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    ∃ x : Fin 14 → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ 6 :=
  real_upper_of_triples triple A ha

theorem exact_six :
    (∀ A : Matrix (Fin 14) (Fin 14) ℝ, (∀ i j, |A i j| ≤ 1) →
      ∃ x : Fin 14 → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ 6) ∧
    (∃ A : Matrix (Fin 14) (Fin 14) ℝ, (∀ i j, |A i j| ≤ 1) ∧
      ∀ x : Fin 14 → ℝ, (∀ j, x j = 1 ∨ x j = -1) →
        ∃ i, 6 ≤ |∑ j, A i j * x j|) :=
  ⟨real_upper,real_lower⟩

end Spencer.Exact14
