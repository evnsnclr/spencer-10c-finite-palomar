module

public import Mathlib.Data.Real.Basic
public import Spencer.Sixteen.Defs

@[expose] public section

namespace Spencer16
open Finset

noncomputable def excluded (a : Fin 16 → ℝ) : Finset Ω :=
  univ.filter fun b => 7 < |∑ j, a j * (signOf b j : ℝ)|

end Spencer16
