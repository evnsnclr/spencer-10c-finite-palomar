module

public import Spencer.Lower13Real
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Padding the order-thirteen lower witness with one zero row and column. -/
set_option autoImplicit false
namespace Spencer.Exact14

noncomputable def witness : Matrix (Fin 14) (Fin 14) ℝ :=
  Matrix.of fun i => Fin.cases (motive := fun _ => Fin 14 → ℝ)
    (fun _ => 0) (fun u => Fin.cases 0 (fun v => Spencer.Lower13.witness u v)) i

theorem witness_entries : ∀ i j, |witness i j| ≤ 1 := by
  intro i j
  cases i using Fin.cases with
  | zero => simp [witness]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [witness]
    | succ j => simpa [witness] using Spencer.Lower13.witness_entries i j

theorem witness_lower (x : Fin 14 → ℝ) (hx : ∀ j, x j = 1 ∨ x j = -1) :
    ∃ i, 6 ≤ |∑ j, witness i j * x j| := by
  obtain ⟨i,hi⟩ := Spencer.Lower13.lower_bound (fun j => x j.succ) (fun j => hx j.succ)
  refine ⟨i.succ,?_⟩
  rw [Fin.sum_univ_succ]
  simpa [witness] using hi

theorem real_lower :
    ∃ A : Matrix (Fin 14) (Fin 14) ℝ, (∀ i j, |A i j| ≤ 1) ∧
      ∀ x : Fin 14 → ℝ, (∀ j, x j = 1 ∨ x j = -1) →
        ∃ i, 6 ≤ |∑ j, A i j * x j| :=
  ⟨witness,witness_entries,witness_lower⟩

end Spencer.Exact14
