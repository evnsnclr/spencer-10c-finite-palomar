module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# The fourteen-coordinate sign cube and its cylinder sets

We count both antipodes. Thus all set sizes in this formalization are twice
the counts of antipodal pairs in the accompanying finite-dimensional proof.
-/

namespace Spencer14

open Finset

abbrev Ω := Fin 14 → Bool
abbrev Row := Fin 14 → ℤ

def signOf (b : Ω) (j : Fin 14) : ℤ := if b j then 1 else -1

def badSet (r : Row) : Finset Ω := univ.filter fun b => 7 ≤ |∑ j, r j * signOf b j|

def Tern (r : Row) : Prop := ∀ j, r j = -1 ∨ r j = 0 ∨ r j = 1

def supp (r : Row) : ℕ := (univ.filter fun j => r j ≠ 0).card

abbrev CYL := {r : Row // Tern r ∧ supp r = 13}
abbrev LOW := {r : Row // Tern r ∧ supp r = 11}

def C (r : CYL) := badSet r.val
def L (r : LOW) := badSet r.val

end Spencer14
