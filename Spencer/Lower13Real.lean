module

public import Spencer.Lower13
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace Spencer.Lower13
open Spencer.Suffix

theorem hit_word (b : Fin 13 → Bool) :
    ∃ i, 6 ≤ |∑ j, A i j * word b j| := by
  have hc := test_false no_misses b
  simp only [missed, Bool.not_eq_false', List.any_eq_true, table] at hc
  obtain ⟨r, hr, h⟩ := hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  exact ⟨i, by simpa only [hits, decide_eq_true_eq, zip_ofFn, List.sum_ofFn] using h⟩

noncomputable def witness : Matrix (Fin 13) (Fin 13) ℝ :=
  Matrix.of fun i j => (A i j : ℝ)

theorem witness_entries : ∀ i j, |witness i j| ≤ 1 := by
  intro i j
  change |(A i j : ℝ)| ≤ 1
  exact_mod_cast inside i j

theorem lower_bound (x : Fin 13 → ℝ) (hx : ∀ j, x j = 1 ∨ x j = -1) :
    ∃ i, 6 ≤ |∑ j, witness i j * x j| := by
  classical
  let b : Fin 13 → Bool := fun j => decide (x j = 1)
  have he : ∀ j, (word b j : ℝ) = x j := by
    intro j
    rcases hx j with h | h <;> norm_num [word, sgn, b, h]
  obtain ⟨i, hi⟩ := hit_word b
  refine ⟨i, ?_⟩
  change 6 ≤ |∑ j, (A i j : ℝ) * x j|
  have h := (Int.cast_le (R := ℝ)).mpr hi
  simpa only [Int.cast_ofNat, Int.cast_abs, Int.cast_sum, Int.cast_mul, he] using h

theorem exists_witness :
    ∃ M : Matrix (Fin 13) (Fin 13) ℝ, (∀ i j, |M i j| ≤ 1) ∧
    ∀ x : Fin 13 → ℝ, (∀ j, x j = 1 ∨ x j = -1) →
      ∃ i, 6 ≤ |∑ j, M i j * x j| :=
  ⟨witness, witness_entries, lower_bound⟩

end Spencer.Lower13
