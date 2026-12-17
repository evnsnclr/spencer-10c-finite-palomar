module

public import Spencer.Exact14.Defs

@[expose] public section

/-!
# Savings attributed to unordered triples

The gain table uses antipodal pairs. The predicate `TripleBound` converts the
gain to full sign counts so the remaining calculations use only the full cube.
-/
namespace Spencer.Exact14

def gain : Kind → Kind → Kind → ℕ
  | .C, .C, .C => 9475908
  | .C, .C, .L | .C, .L, .C | .L, .C, .C => 4997459
  | .C, .C, .R | .C, .R, .C | .R, .C, .C => 3896640
  | .C, .C, .T | .C, .T, .C | .T, .C, .C => 7367028
  | .C, .L, .L | .L, .C, .L | .L, .L, .C => 1273038
  | .C, .L, .R | .C, .R, .L | .L, .C, .R | .L, .R, .C | .R, .C, .L | .R, .L, .C => 775280
  | .C, .L, .T | .C, .T, .L | .L, .C, .T | .L, .T, .C | .T, .C, .L | .T, .L, .C => 3510609
  | .C, .R, .T | .C, .T, .R | .R, .C, .T | .R, .T, .C | .T, .C, .R | .T, .R, .C => 2911818
  | .C, .T, .T | .T, .C, .T | .T, .T, .C => 5636406
  | .L, .L, .T | .L, .T, .L | .T, .L, .L => 723804
  | .L, .R, .T | .L, .T, .R | .R, .L, .T | .R, .T, .L | .T, .L, .R | .T, .R, .L => 458574
  | .L, .T, .T | .T, .L, .T | .T, .T, .L => 2355976
  | .R, .T, .T | .T, .R, .T | .T, .T, .R => 1640000
  | .T, .T, .T => 4343936
  | _, _, _ => 0

theorem gain_swap (a b c : Kind) : gain a b c = gain b a c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem gain_swap' (a b c : Kind) : gain a b c = gain a c b := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The overlaps p, q, r concern pairs ab, ac, bc respectively.
The truncated subtraction makes every triple's correction nonnegative. -/
def TripleBound (w : Kind → Kind → ℕ → ℕ) (a b c : Kind) (p q r t : ℕ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 14 →
    k * (k - 2) * (2 * gain a b c) +
      12 * (k * (w a b p + w a c q + w b c r) - 600000) * t ≤
    k * (k - 2) * (w a b p * p + w a c q * q + w b c r * r)

end Spencer.Exact14
