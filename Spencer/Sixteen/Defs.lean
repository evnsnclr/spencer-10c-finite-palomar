module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card

@[expose] public section

/-! The order-16 cube. All counts include both antipodes. -/

namespace Spencer16
open Finset

abbrev Ω := Fin 16 → Bool

def signOf (b : Ω) (j : Fin 16) : ℤ := if b j then 1 else -1

def C (r : Ω) : Finset Ω :=
  univ.filter fun b => 8 ≤ |∑ j, signOf r j * signOf b j|

def color (r : Ω) : Bool := decide ((univ.filter fun i => r i = false).card % 2 = 0)

end Spencer16
