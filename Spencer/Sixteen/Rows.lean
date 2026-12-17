module

public import Spencer.Sixteen.Certificate
public import Spencer.Sixteen.CountProfiles
public import Spencer.Sixteen.RowDefs
public import Mathlib.Data.Finset.SDiff

@[expose] public section

/-!
# The order-16 row alternative

If either of the two sentinel profiles passes the relaxed threshold, a
weighted matching bounds the positive tail by 1,880 words. Otherwise
at most thirteen words of the positive tail have unweighted sum below
eight. Undoing the coordinate changes and including the opposite tail
gives the alternative for the original row.
-/

namespace Spencer16
open Finset Spencer.Suffix
namespace Row

noncomputable def extras (w : Fin 16 → ℝ) : Finset Ω :=
  (positive w 7).filter fun b => (∑ i, word b i) < 8

theorem good_sentinel {d : Data} {q : Prof} {E : List Edge}
    (hq : d.passes q) (hE : E.all (legal joint) = true) (hc : price E = 1880)
    (hs : support E = profiles.filter (fun e => eligible q e.1)) :
    score d.cost profiles ≤ 1880 := by
  have h := matched joint E d.cost d.cost_le d.cost_incompatible hE
  rw [hs,hc,← score_filter _ _ _ (d.cost_missing hq)] at h
  exact h

theorem sorted_row {w : Fin 16 → ℝ} (hw : Sorted w) :
    (positive w 7).card ≤ 1880 ∨ (extras w).card ≤ 13 := by
  let d := fromSorted hw
  have count : (positive w 7).card ≤ score d.cost profiles := by
    refine count_profiles (positive w 7) d.cost fun b hb => ?_
    have h : d.passes (Row.split b) := passes_split hw b ((mem_positive (w := w) (h := 7) (b := b)).mp hb)
    simp [Data.cost,h]
  by_cases hr : d.passes R
  · exact Or.inl (count.trans (good_sentinel hr validR priceR coversR))
  by_cases hs : d.passes S
  · exact Or.inl (count.trans (good_sentinel hs validS priceS coversS))
  right
  rw [← rare]
  refine count_profiles (extras w) (fun p => if outside p then 1 else 0) fun b hb => ?_
  rw [extras,mem_filter] at hb
  obtain ⟨hb,hsum⟩ := hb
  have h : d.passes (Row.split b) := passes_split hw b ((mem_positive (w := w) (h := 7) (b := b)).mp hb)
  have hR := d.difference h (by decide : R.1.length = 8) hr
  have hS := d.difference h (by decide : S.1.length = 8) hs
  simp only [outside,split_sum,hsum,decide_true,d.one h,hR,hS,Bool.and_self,↓reduceIte,le_refl]

noncomputable def center (a : Fin 16 → ℝ) : Ω := fun j => decide (0 ≤ a j)

theorem twisted_sum (a : Fin 16 → ℝ) (b : Ω) :
    (∑ i, word (twist a b) i) = ∑ j, signOf (center a) j * signOf b j := by
  rw [← Equiv.sum_comp (perm a) (fun j => signOf (center a) j * signOf b j)]
  refine sum_congr rfl fun i _ => ?_
  rw [word_twist]
  have h : orient (a (perm a i)) = signOf (center a) (perm a i) := by
    by_cases hi : a (perm a i) < 0
    · simp [orient,signOf,center,hi,not_le.mpr hi]
    · simp [orient,signOf,center,hi,not_lt.mp hi]
  rw [h]
  rfl

theorem excluded_eq (a : Fin 16 → ℝ) : excluded a = bad a 7 := rfl

theorem recover (a : Fin 16 → ℝ) :
    (excluded a \ C (center a)).card ≤ 2*(extras (weights a)).card := by
  let T := excluded a \ C (center a)
  let P := T.filter (fun b => 7 < wt a (word b))
  have below (b : Ω) (hb : b ∈ T) : |∑ i, word (twist a b) i| < 8 := by
    rw [twisted_sum]
    exact lt_of_not_ge (fun h => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hp : P.card ≤ (extras (weights a)).card := by
    refine card_le_card_of_injOn (twist a) ?_ (twist_injective a).injOn
    intro b hb
    change b ∈ P at hb
    obtain ⟨hb,hw⟩ := mem_filter.mp hb
    change twist a b ∈ extras (weights a)
    rw [extras,mem_filter,mem_positive,wt_twist]
    exact ⟨hw,(abs_lt.mp (below b hb)).2⟩
  have hn : (T \ P).card ≤ (extras (weights a)).card := by
    refine card_le_card_of_injOn (opposite ∘ twist a) ?_
      ((opposite_injective 16).comp (twist_injective a)).injOn
    intro b hb
    change b ∈ T \ P at hb
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
    have he : b ∈ excluded a := (mem_sdiff.mp hb).1
    rw [excluded_eq,mem_bad] at he
    have hw : -(wt a (word b)) > 7 := by
      rcases lt_abs.mp he with h|h
      · exact (hn (mem_filter.mpr ⟨hb,h⟩)).elim
      · linarith
    change opposite (twist a b) ∈ extras (weights a)
    rw [extras,mem_filter,mem_positive]
    constructor
    · simpa only [wt_opposite,wt_twist] using hw
    · simp only [word_opposite,Finset.sum_neg_distrib]
      exact neg_lt.mp (abs_lt.mp (below b hb)).1
  have hP : P ⊆ T := filter_subset _ _
  have he := card_sdiff_of_subset hP
  change T.card ≤ _
  omega

end Row

theorem row_bound (a : Fin 16 → ℝ) (ha : ∀ j, |a j| ≤ 1) :
    (excluded a).card ≤ 3760 ∨ ∃ c, (excluded a \ C c).card ≤ 26 := by
  rcases Row.sorted_row (sorted_weights ha) with hs|he
  · left
    rw [Row.excluded_eq]
    have := bad_le_twice a 7
    omega
  · refine Or.inr ⟨Row.center a,?_⟩
    have := Row.recover a
    omega

end Spencer16
