module

public import Spencer.Exact14.BitRow

@[expose] public section

/-!
# Recovering the actual row after sorting and flipping coordinates

The certificate counts exceptional words only on the positive tail of
a sorted row. The argument below lifts this to a two-sided exceptional set
on the original, shared sign cube.
-/

namespace Spencer.Exact14
open Finset Suffix
noncomputable section

variable {k : Kind} {a : Fin 14 → ℝ}

def canonical (k : Kind) (a : Fin 14 → ℝ) : Row := fun i =>
  k.low * orient (a i) + (2-k.low) * mask a k.weak i

lemma abs_canonical (k : Kind) (a : Fin 14 → ℝ) (j : Fin 14) :
    |canonical k a j| = if ((perm a).symm j).val < k.weak then k.low else 2 := by
  unfold canonical mask orient
  cases k <;> simp only [Kind.low] <;> split_ifs <;> norm_num

def make (k : Kind) (a : Fin 14 → ℝ) : Template where
  kind := k
  row := canonical k a
  legal := by intro i; rw [abs_canonical]; split <;> simp
  count := by
    have hn : k.low ≠ 2 := by cases k <;> decide
    rw [card_filter, ← Equiv.sum_comp (perm a)
      (fun j => if |canonical k a j| ≠ 2 then 1 else (0 : ℕ))]
    simp only [abs_canonical, Equiv.symm_apply_apply, ne_eq]
    have h (i : Fin 14) :
        (if ¬(if i.val < k.weak then k.low else 2) = 2 then 1 else 0) =
          (if i.val < k.weak then 1 else (0:ℕ)) := by split_ifs <;> simp_all
    simp only [h]
    cases k <;> decide +kernel

lemma dot_canonical (k : Kind) (a : Fin 14 → ℝ) (b : Cube) :
    (∑ i, canonical k a i * word b i) = k.value (List.ofFn (word (twist a b))) := by
  have h0 := mask_dot a 0 b
  simp only [mask, Nat.not_lt_zero, ↓reduceIte, List.drop_zero] at h0
  simp only [canonical, add_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum,
    mask_dot, h0, Kind.value]

lemma size_test (k : Kind) :
    count (fun x => decide (12 < |k.value x|)) 14 [] ≤ k.size := by
  rw [← (Bits.rowMask_ok k (fun v => decide (12 < |v|))).pop_eq]
  cases k <;> decide +kernel

lemma size_make (k : Kind) (a : Fin 14 → ℝ) :
    (make k a).set.card ≤ k.size := by
  let U := univ.filter fun b : Cube => decide (12 < |k.value (List.ofFn (word b))|)
  have h : (make k a).set.card ≤ U.card := by
    refine card_le_card_of_injOn (twist a) ?_ (twist_injective a).injOn
    intro b hb
    change b ∈ event (canonical k a) at hb
    have hx := (mem_event (r := canonical k a) (b := b)).mp hb
    rw [dot_canonical] at hx
    rw [Finset.mem_coe, mem_filter]
    exact ⟨mem_univ _, decide_eq_true hx⟩
  have hc : U.card = count (fun x => decide (12 < |k.value x|)) 14 [] :=
    card_test (fun x => decide (12 < |k.value x|)) 14
  exact h.trans (hc.le.trans (size_test k))

lemma miss_abs (a : Fin 14 → ℝ) (E : Finset Cube)
    (he : ∀ b, opposite b ∈ E → b ∈ E) :
    (bad a 6 \ E).card ≤ 2 * (positive a 6 \ E).card := by
  let V := positive a 6 \ E
  have hsub : bad a 6 \ E ⊆ V ∪ V.image opposite := by
    intro b hb
    rw [mem_sdiff, mem_bad] at hb
    rw [mem_union]
    rcases lt_abs.mp hb.1 with h | h
    · left
      rw [mem_sdiff, mem_positive]
      exact ⟨h,hb.2⟩
    · right
      rw [mem_image]
      refine ⟨opposite b, ?_,by funext i; simp [opposite]⟩
      rw [mem_sdiff, mem_positive, wt_opposite]
      exact ⟨by linarith,fun h' => hb.2 (he b h')⟩
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h' : (V.image opposite).card ≤ V.card := card_image_le
  change _ ≤ 2 * V.card
  omega

theorem missing_bound (k : Kind) (a : Fin 14 → ℝ) :
    (bad a 6 \ (make k a).set).card ≤ 2 * k.loss (weights a) := by
  change (bad a 6 \ event (canonical k a)).card ≤ _
  have he (b : Cube) : opposite b ∈ event (canonical k a) → b ∈ event (canonical k a) := by
    simp only [mem_event, word_opposite, mul_neg, Finset.sum_neg_distrib, abs_neg,imp_self]
  refine (miss_abs _ _ he).trans (Nat.mul_le_mul_left 2 ?_)
  refine card_le_card_of_injOn (twist a) ?_ (twist_injective a).injOn
  intro b hb
  rw [Finset.mem_coe, mem_sdiff, mem_positive, mem_event] at hb
  rw [Finset.mem_coe, mem_filter, mem_positive, wt_twist, ← dot_canonical]
  exact ⟨hb.1, (le_abs_self _).trans (le_of_not_gt hb.2)⟩

end
end Spencer.Exact14
