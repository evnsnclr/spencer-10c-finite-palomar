module

public import Spencer.Normalize
public import Spencer.Sixteen.Defs

@[expose] public section

/-! Profiles of sixteen-coordinate words retain the first eight signs and
the sum of the remaining eight. Their multiplicities are binomial. -/

namespace Spencer16.Row
open Finset Spencer.Suffix

abbrev Prof := List ℤ × ℤ
abbrev Entry := Prof × ℕ

def prefixes : ℕ → List ℤ → List (List ℤ)
  | 0, z => [z]
  | n+1, z => prefixes n (1 :: z) ++ prefixes n (-1 :: z)

def tailCounts : List (ℤ × ℕ) :=
  [(8,1),(6,8),(4,28),(2,56),(0,70),(-2,56),(-4,28),(-6,8),(-8,1)]

def profiles : List Entry :=
  (prefixes 8 []).flatMap fun x => tailCounts.map fun q => ((x,q.1),q.2)

def left (b : Ω) (i : Fin 8) := b (Fin.castAdd 8 i)
def right (b : Ω) (i : Fin 8) := b (Fin.natAdd 8 i)

def split (b : Ω) : Prof := (List.ofFn (word (left b)), ∑ i, word (right b) i)

end Spencer16.Row
