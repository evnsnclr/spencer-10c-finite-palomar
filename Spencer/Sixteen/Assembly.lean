module

public import Spencer.Sixteen.Reduction
public import Spencer.Sixteen.RowDefs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! # Order sixteen, from the union estimate to actual sign vectors -/
namespace Spencer16
open Finset

def RowBound : Prop :=
  ∀ a : Fin 16 → ℝ, (∀ j, |a j| ≤ 1) →
    (excluded a).card ≤ 3760 ∨ ∃ c, (excluded a \ C c).card ≤ 26

theorem count_of_bounds (h : Bounds C color) (hc : Budget.CoreBound C) (hr : RowBound)
    (A : Matrix (Fin 16) (Fin 16) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    286 ≤ (univ.filter fun b : Ω =>
      ∀ i, |∑ j, A i j * (if b j then 1 else -1)| ≤ 7).card := by
  let U := univ.biUnion fun i => excluded (A i)
  have hu : U.card + 286 ≤ 65536 :=
    Budget.reduce h hc (fun i => excluded (A i)) (fun i => hr (A i) (ha i))
  have hsub : (univ \ U) ⊆ (univ.filter fun b : Ω =>
      ∀ i, |∑ j, A i j * (if b j then 1 else -1)| ≤ 7) := by
    intro b hb
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    by_contra! hi
    apply (mem_sdiff.mp hb).2
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    simpa only [signOf,apply_ite Int.cast,Int.cast_one,Int.cast_neg] using hi
  apply le_trans _ (card_le_card hsub)
  rw [card_sdiff_of_subset (subset_univ _)]
  have hsize : (univ : Finset Ω).card = 65536 := by simp [Ω]
  omega

end Spencer16
