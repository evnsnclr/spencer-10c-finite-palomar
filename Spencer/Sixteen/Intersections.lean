module

public import Spencer.Sixteen.IntersectionsCases

@[expose] public section

/-! # Parity-sensitive pair and triple intersection estimates for order sixteen -/

namespace Spencer16
open Finset Profile

theorem bounds : Bounds C color where
  cardC := by
    intro a
    rw [← inter_self (C a),pair_card,show dist a a = 0 by simp [dist]]
    decide
  pair := by
    intro a b
    rw [pair_base_eq,pair_card]
    exact (pair_calc _ (mem_range.mpr (Nat.lt_succ_of_le (dist_le a b)))).2.1
  large := by
    intro a b
    rw [pair_card]
    exact (pair_calc _ (mem_range.mpr (Nat.lt_succ_of_le (dist_le a b)))).2.2
  third := fun a b c => (triple_bounds a b c).1
  gain := fun a b c => (triple_bounds a b c).2.1
  tiny := fun a b c => (triple_bounds a b c).2.2

end Spencer16
