module

public import Spencer.Thirteen.Upper
public import Spencer.Lower13Real

@[expose] public section

namespace Spencer.Thirteen

/-- The real order-13 discrepancy threshold is exactly six.
The universal upper bound and attainment both use real entries in [-1,1]
and a signing by real numbers in the two-point set {-1,1}. -/
theorem exact_discrepancy :
    (∀ A : Matrix (Fin 13) (Fin 13) ℝ, (∀ i j, |A i j| ≤ 1) →
      ∃ x : Fin 13 → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ 6) ∧
    (∃ A : Matrix (Fin 13) (Fin 13) ℝ, (∀ i j, |A i j| ≤ 1) ∧
      ∀ x : Fin 13 → ℝ, (∀ j, x j = 1 ∨ x j = -1) → ∃ i, 6 ≤ |∑ j, A i j * x j|) :=
  ⟨real_upper, Spencer.Lower13.exists_witness⟩

end Spencer.Thirteen
