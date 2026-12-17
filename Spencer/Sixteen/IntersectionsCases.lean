module

public import Spencer.Sixteen.IntersectionsPair

@[expose] public section

/-!
# Kernel evaluation of all order-sixteen profiles

Every ordered triple of centers induces one of the 969 quadruples of
nonnegative counts summing to sixteen. No ordering of rows or assumption
of distinctness is made in this check.
-/
namespace Spencer16.Profile
open Finset Kind

def Cert (p q r t x y z w : ℕ) : Prop :=
  (p ≤ 500 → q ≤ 500 → r ≤ 500 →
    33*t + 4*(x+y+z) ≤ 33*w + 4*(p+q+r)) ∧
  (500 < p → p < 1290 → r ≤ 500 →
    130 + t ≤ q ∨ (q = 140 ∧ t ≤ 70)) ∧
  (p = 140 → q = 140 → r ≤ 500 → t ≤ 10)

instance (p q r t x y z w : ℕ) : Decidable (Cert p q r t x y z w) := by
  unfold Cert
  infer_instance

abbrev valid (a b c d : ℕ) :=
  Cert (pairTab (c+d)) (pairTab (b+d)) (pairTab (b+c)) (eval3 a b c d)
    (pairBase (c+d)) (pairBase (b+d)) (pairBase (b+c)) (tripleBase (c+d) (b+c))

set_option maxHeartbeats 6500000 in
theorem check_all : ∀ a ∈ range 17, ∀ b ∈ range (17-a), ∀ c ∈ range (17-a-b),
    valid a b c (16-a-b-c) := by
  decide +kernel

theorem check_counts (a b c d : ℕ) (hs : a+b+c+d=16) : valid a b c d := by
  have h := check_all a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega))
    c (mem_range.mpr (by omega))
  rwa [show 16-a-b-c = d by omega] at h

theorem triple_bounds (r s t : Ω) :
    Cert (C r ∩ C s).card (C r ∩ C t).card (C s ∩ C t).card
      (C r ∩ C s ∩ C t).card (p₀ (color r) (color s)) (p₀ (color r) (color t))
      (p₀ (color s) (color t)) (t₀ (color r) (color s) (color t)) := by
  obtain ⟨h1,h2,h3⟩ := dist_profile r s t
  have h := triple_card r s t
  dsimp only at h
  simp only [pair_card,pair_base_eq,triple_base_eq,h1,h2,h3,h]
  exact check_counts _ _ _ _ (count_sum r s t)

end Spencer16.Profile
