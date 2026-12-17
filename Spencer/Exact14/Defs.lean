module

public import Spencer.Normalize
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Order 14 at threshold 6

We count both signs of every antipodal pair. Each template has a row of
integer coefficients scaled by two. The residual template has no bad signs.
-/

namespace Spencer.Exact14
open Finset Suffix

abbrev Cube := Fin 14 → Bool
abbrev Row := Fin 14 → ℤ

inductive Kind
  | C | T | L | R
  deriving DecidableEq, Repr

/-- Number of coordinates of smaller absolute value. -/
def Kind.weak : Kind → ℕ
  | .C => 1
  | .T | .L => 3
  | .R => 14

/-- Smaller absolute value, in half-units. -/
def Kind.low : Kind → ℤ
  | .T => 1
  | _ => 0

/-- Template size on the full sign cube. -/
def Kind.size : Kind → ℕ
  | .C => 1512
  | .T => 1292
  | .L => 1072
  | .R => 0

/-- Number of extra excluded signs allowed outside the template. -/
def Kind.extra : Kind → ℕ
  | .C => 40
  | .T => 54
  | .L => 0
  | .R => 964

def event (r : Row) : Finset Cube :=
  univ.filter fun b => 12 < |∑ i, r i * word b i|

structure Template where
  kind : Kind
  row : Row
  legal : ∀ i, |row i| = 2 ∨ |row i| = kind.low
  count : (univ.filter fun i => |row i| ≠ 2).card = kind.weak

def Template.set (A : Template) : Finset Cube := event A.row

theorem mem_event {r : Row} {b : Cube} :
    b ∈ event r ↔ 12 < |∑ i, r i * word b i| := by simp [event]

end Spencer.Exact14
