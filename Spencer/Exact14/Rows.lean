module

public import Spencer.Exact14.Lift
public import Spencer.Exact14.RowCert

@[expose] public section

/-!
# The four possible budgets for each real row
-/

namespace Spencer.Exact14
open Finset Suffix

theorem classify (a : Fin 14 → ℝ) (ha : ∀ j, |a j| ≤ 1) :
    ∃ A : Template, A.set.card ≤ A.kind.size ∧
      (bad a 6 \ A.set).card ≤ A.kind.extra := by
  obtain ⟨k,hk⟩ := sorted (sorted_weights ha)
  exact ⟨make k a, size_make k a, (missing_bound k a).trans hk⟩

end Spencer.Exact14
