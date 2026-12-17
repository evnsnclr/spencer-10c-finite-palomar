module

public import Spencer.Sixteen.IntersectionsEval

@[expose] public section

/-! # Intersections of two order-sixteen folded balls -/
namespace Spencer16.Profile
open Finset Kind

def pairTab (d : ℕ) : ℕ :=
  let u := min d (16 - d)
  if u = 0 then 5034 else if u ≤ 2 then 2304 else if u ≤ 4 then 1160
  else if u ≤ 6 then 500 else if u = 7 then 140 else 280

def pairBase (d : ℕ) := if d % 2 = 0 then 280 else 140

def tripleBase (d e : ℕ) := if d % 2 = 0 ∧ e % 2 = 0 then 8 else 2

set_option maxHeartbeats 2000000 in
lemma pair_calc : ∀ d ∈ range 17,
    eval3 (16-d) 0 d 0 = pairTab d ∧ pairBase d ≤ pairTab d ∧
    (500 < pairTab d → 1160 ≤ pairTab d) := by
  decide +kernel

lemma pair_card (r s : Ω) : (C r ∩ C s).card = pairTab (dist r s) := by
  let l := profile r s r
  have h1 : dist r s = l.count aba + l.count abb := (dist_profile r s r).1
  have h2 : dist r r = l.count aab + l.count abb := (dist_profile r s r).2.1
  have h3 : dist r r = 0 := by simp [dist]
  have h4 : l.count aaa + l.count aab + l.count aba + l.count abb = 16 := count_sum r s r
  have hc : (C r ∩ C s ∩ C r).card =
      eval3 (l.count aaa) (l.count aab) (l.count aba) (l.count abb) := triple_card r s r
  rw [inter_right_comm,inter_self,show l.count aaa = 16 - dist r s by omega,
    show l.count aab = 0 by omega,show l.count aba = dist r s by omega,
    show l.count abb = 0 by omega] at hc
  exact hc.trans (pair_calc _ (mem_range.mpr (Nat.lt_succ_of_le (dist_le r s)))).1

lemma pair_base_eq (r s : Ω) : p₀ (color r) (color s) = pairBase (dist r s) := by
  simp only [p₀,color_dist,pairBase]

lemma triple_base_eq (r s t : Ω) :
    t₀ (color r) (color s) (color t) = tripleBase (dist r s) (dist s t) := by
  simp only [t₀,color_dist,tripleBase]

end Spencer16.Profile
