module

public import Spencer.Sixteen.Assembly
public import Spencer.Sixteen.Moments

@[expose] public section

/-! # At least 286 good signings once the row and geometric bounds hold -/
namespace Spencer16
open Finset

theorem count_of_geometry (h : Bounds C color) (hr : RowBound)
    (A : Matrix (Fin 16) (Fin 16) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    286 ≤ (univ.filter fun b : Ω =>
      ∀ i, |∑ j, A i j * (if b j then 1 else -1)| ≤ 7).card :=
  count_of_bounds h (Moments.light h) hr A ha

end Spencer16
