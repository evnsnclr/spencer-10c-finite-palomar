module

public import Spencer.Thirteen.Exact
public import Spencer.Exact14.Exact
public import Spencer.Sixteen.Exact

/-!
# Exact discrepancy of real matrices at orders 13, 14 and 16

For a real `n × n` matrix `A` write `disc A` for the least value of `‖A x‖_∞`
over signings `x ∈ {-1, 1}ⁿ`, and let `f n` be the largest `disc A` over
matrices with entries in `[-1, 1]`.

The three statements say `f 13 = 6`, `f 14 = 6` and `f 16 = 7`. Each is a pair:
every matrix with entries in `[-1, 1]` has a signing with all absolute row sums
at most the value, and some such matrix has, for every signing, a row with
absolute sum at least the value.

Since `6/√13`, `6/√14` and `7/√16` are all below `5/√8`, none of these orders
improves the lower bound on the constant 10c of the optimization constants
collection. The statements use only Mathlib notions.
-/

@[expose] public section

namespace Spencer10c

/-- The largest discrepancy of a real `13 × 13` matrix with entries in `[-1, 1]` is exactly `6`. -/
theorem exact_order_13 :
    (∀ A : Fin 13 → Fin 13 → ℝ, (∀ i j : Fin 13, |A i j| ≤ 1) →
      ∃ x : Fin 13 → ℝ, (∀ j : Fin 13, x j = 1 ∨ x j = -1) ∧
        ∀ i : Fin 13, |∑ j : Fin 13, A i j * x j| ≤ 6) ∧
    (∃ A : Fin 13 → Fin 13 → ℝ, (∀ i j : Fin 13, |A i j| ≤ 1) ∧
      ∀ x : Fin 13 → ℝ, (∀ j : Fin 13, x j = 1 ∨ x j = -1) →
        ∃ i : Fin 13, 6 ≤ |∑ j : Fin 13, A i j * x j|) :=
  Spencer.Thirteen.exact_discrepancy

/-- The largest discrepancy of a real `14 × 14` matrix with entries in `[-1, 1]` is exactly `6`. -/
theorem exact_order_14 :
    (∀ A : Fin 14 → Fin 14 → ℝ, (∀ i j : Fin 14, |A i j| ≤ 1) →
      ∃ x : Fin 14 → ℝ, (∀ j : Fin 14, x j = 1 ∨ x j = -1) ∧
        ∀ i : Fin 14, |∑ j : Fin 14, A i j * x j| ≤ 6) ∧
    (∃ A : Fin 14 → Fin 14 → ℝ, (∀ i j : Fin 14, |A i j| ≤ 1) ∧
      ∀ x : Fin 14 → ℝ, (∀ j : Fin 14, x j = 1 ∨ x j = -1) →
        ∃ i : Fin 14, 6 ≤ |∑ j : Fin 14, A i j * x j|) :=
  Spencer.Exact14.exact_six

/-- The largest discrepancy of a real `16 × 16` matrix with entries in `[-1, 1]` is exactly `7`. -/
theorem exact_order_16 :
    (∀ A : Fin 16 → Fin 16 → ℝ, (∀ i j : Fin 16, |A i j| ≤ 1) →
      ∃ x : Fin 16 → ℝ, (∀ j : Fin 16, x j = 1 ∨ x j = -1) ∧
        ∀ i : Fin 16, |∑ j : Fin 16, A i j * x j| ≤ 7) ∧
    (∃ A : Fin 16 → Fin 16 → ℝ, (∀ i j : Fin 16, |A i j| ≤ 1) ∧
      ∀ x : Fin 16 → ℝ, (∀ j : Fin 16, x j = 1 ∨ x j = -1) →
        ∃ i : Fin 16, 7 ≤ |∑ j : Fin 16, A i j * x j|) :=
  Spencer16.exact_discrepancy

end Spencer10c
