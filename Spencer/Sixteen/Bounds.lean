module

public import Spencer.Sixteen.Defs

@[expose] public section

/-! Parity-sensitive intersection bounds for the order-16 proof. -/

namespace Spencer16
open Finset

def p₀ (a b : Bool) : ℕ := if a = b then 280 else 140
def t₀ (a b c : Bool) : ℕ := if a = b ∧ b = c then 8 else 2

structure Bounds {X Y : Type} [DecidableEq X] (B : Y → Finset X) (f : Y → Bool) : Prop where
  cardC : ∀ a, (B a).card = 5034
  pair : ∀ a b, p₀ (f a) (f b) ≤ (B a ∩ B b).card
  large : ∀ a b, 500 < (B a ∩ B b).card → 1160 ≤ (B a ∩ B b).card
  third : ∀ a b c, (B a ∩ B b).card ≤ 500 → (B a ∩ B c).card ≤ 500 →
    (B b ∩ B c).card ≤ 500 →
    33*(B a ∩ B b ∩ B c).card + 4*(p₀ (f a) (f b) + p₀ (f a) (f c) + p₀ (f b) (f c)) ≤
      33*t₀ (f a) (f b) (f c) +
      4*((B a ∩ B b).card + (B a ∩ B c).card + (B b ∩ B c).card)
  gain : ∀ a b c, 500 < (B a ∩ B b).card → (B a ∩ B b).card < 1290 →
    (B b ∩ B c).card ≤ 500 →
    130 + (B a ∩ B b ∩ B c).card ≤ (B a ∩ B c).card ∨
      ((B a ∩ B c).card = 140 ∧ (B a ∩ B b ∩ B c).card ≤ 70)
  tiny : ∀ a b c, (B a ∩ B b).card = 140 → (B a ∩ B c).card = 140 →
    (B b ∩ B c).card ≤ 500 → (B a ∩ B b ∩ B c).card ≤ 10

end Spencer16
