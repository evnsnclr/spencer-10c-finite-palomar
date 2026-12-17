module

public import Spencer.Suffix

@[expose] public section

/-!
# Sorting and undoing sign changes on a single row

All statements about intersections of different rows are made on the
original cube. Sorting and orienting each coordinate separately is used
only within one row. Masked rows are returned in original coordinates.
-/

namespace Spencer.Suffix
open Finset
noncomputable section

variable {n : ℕ}

def perm (a : Fin n → ℝ) := Tuple.sort fun i => |a i|

def weights (a : Fin n → ℝ) : Fin n → ℝ := fun i => |a (perm a i)|

theorem sorted_weights {a : Fin n → ℝ} (ha : ∀ i, |a i| ≤ 1) : Sorted (weights a) :=
  ⟨Tuple.monotone_sort (fun i => |a i|), fun _ => abs_nonneg _, fun i => ha (perm a i)⟩

def orient (x : ℝ) : ℤ := if x < 0 then -1 else 1

theorem orient_abs (x : ℝ) : |x| * (orient x : ℝ) = x := by
  unfold orient
  split_ifs with h
  · simp [abs_of_neg h]
  · simp [abs_of_nonneg (not_lt.mp h)]

def twist (a : Fin n → ℝ) (b : Fin n → Bool) : Fin n → Bool := fun i =>
  if a (perm a i) < 0 then !b (perm a i) else b (perm a i)

theorem twist_injective (a : Fin n → ℝ) : Function.Injective (twist a) := by
  intro b c h
  funext j
  have := congrFun h ((perm a).symm j)
  simp only [twist, Equiv.apply_symm_apply] at this
  split_ifs at this <;> simpa using this

theorem word_twist (a : Fin n → ℝ) (b : Fin n → Bool) (i : Fin n) :
    word (twist a b) i = orient (a (perm a i)) * word b (perm a i) := by
  by_cases hx : a (perm a i) < 0 <;> cases hb : b (perm a i) <;>
    simp [twist, orient, word, sgn, hx, hb]

theorem wt_twist (a : Fin n → ℝ) (b : Fin n → Bool) :
    wt (weights a) (word (twist a b)) = wt a (word b) := by
  unfold wt
  rw [← Equiv.sum_comp (perm a) (fun i => a i * (word b i : ℝ))]
  apply sum_congr rfl
  intro i _
  rw [word_twist, Int.cast_mul, ← mul_assoc, weights, orient_abs]

def opposite (b : Fin n → Bool) : Fin n → Bool := fun i => !b i

theorem opposite_injective (n : ℕ) : Function.Injective (@opposite n) := by
  intro b c h
  funext i
  simpa [opposite] using congrFun h i

theorem word_opposite (b : Fin n → Bool) (i : Fin n) :
    word (opposite b) i = -word b i := by
  unfold word opposite
  cases b i <;> simp [sgn]

theorem wt_opposite (a : Fin n → ℝ) (b : Fin n → Bool) :
    wt a (word (opposite b)) = - wt a (word b) := by
  simp [wt, word_opposite, mul_neg, sum_neg_distrib]

def positive (w : Fin n → ℝ) (h : ℝ) : Finset (Fin n → Bool) :=
  univ.filter fun b => h < wt w (word b)

def bad (a : Fin n → ℝ) (h : ℝ) : Finset (Fin n → Bool) :=
  univ.filter fun b => h < |wt a (word b)|

theorem mem_positive {w : Fin n → ℝ} {h : ℝ} {b : Fin n → Bool} :
    b ∈ positive w h ↔ h < wt w (word b) := by simp [positive]

theorem mem_bad {a : Fin n → ℝ} {h : ℝ} {b : Fin n → Bool} :
    b ∈ bad a h ↔ h < |wt a (word b)| := by simp [bad]

theorem bad_le_twice (a : Fin n → ℝ) (h : ℝ) :
    (bad a h).card ≤ 2 * (positive (weights a) h).card := by
  let neg := univ.filter fun b : Fin n → Bool => h < -wt a (word b)
  have hsub : bad a h ⊆ positive a h ∪ neg := by
    intro b hb
    rcases lt_abs.mp (mem_bad.mp hb) with h₁ | h₂
    · exact mem_union_left _ (mem_positive.mpr h₁)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by linarith⟩)
  have hpos : (positive a h).card ≤ (positive (weights a) h).card := by
    refine card_le_card_of_injOn (twist a) ?_ (twist_injective a).injOn
    intro b hb
    rw [Finset.mem_coe, mem_positive, wt_twist]
    exact mem_positive.mp hb
  have hneg : neg.card ≤ (positive a h).card := by
    refine card_le_card_of_injOn opposite ?_ (opposite_injective n).injOn
    intro b hb
    rw [Finset.mem_coe, mem_positive, wt_opposite]
    exact (mem_filter.mp hb).2
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- The integer sign row obtained by dropping its first `k` lightest
positions. The output is indexed in original order. -/
def mask (a : Fin n → ℝ) (k : ℕ) (j : Fin n) : ℤ :=
  if ((perm a).symm j).val < k then 0 else orient (a j)

theorem mask_tern (a : Fin n → ℝ) (k : ℕ) (j : Fin n) :
    mask a k j = -1 ∨ mask a k j = 0 ∨ mask a k j = 1 := by
  unfold mask orient
  split_ifs <;> simp

theorem mask_support (a : Fin n → ℝ) (k : ℕ) :
    (univ.filter fun j => mask a k j ≠ 0).card =
    (univ.filter fun i : Fin n => ¬ i.val < k).card := by
  rw [card_filter, card_filter, ← Equiv.sum_comp (perm a) (fun j => if mask a k j ≠ 0 then 1 else 0)]
  apply sum_congr rfl
  intro i _
  simp only [mask, Equiv.symm_apply_apply]
  unfold orient
  split_ifs <;> simp_all

theorem sum_drop (z : Fin n → ℤ) (k : ℕ) :
    ((List.ofFn z).drop k).sum = ∑ i, if i.val < k then 0 else z i := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => rw [List.drop_zero, List.sum_ofFn]; simp
    | succ k =>
      rw [List.ofFn_succ, List.drop_succ_cons, ih, Fin.sum_univ_succ]
      simp

theorem mask_dot (a : Fin n → ℝ) (k : ℕ) (b : Fin n → Bool) :
    (∑ j, mask a k j * word b j) = ((List.ofFn (word (twist a b))).drop k).sum := by
  rw [sum_drop, ← Equiv.sum_comp (perm a) (fun j => mask a k j * word b j)]
  apply sum_congr rfl
  intro i _
  simp only [mask, Equiv.symm_apply_apply, word_twist]
  split <;> simp

/-- Lifting a bound for the sorted positive tail to both signs in the
original coordinates. -/
theorem bad_mask {a : Fin n → ℝ} {h : ℝ} {k : ℕ}
    (hp : ∀ b ∈ positive (weights a) h, 7 ≤ ((List.ofFn (word b)).drop k).sum)
    (b : Fin n → Bool) (hb : b ∈ bad a h) :
    7 ≤ |∑ j, mask a k j * word b j| := by
  have step (c : Fin n → Bool) (hc : h < wt a (word c)) :
      7 ≤ ∑ j, mask a k j * word c j := by
    rw [mask_dot]
    exact hp (twist a c) (mem_positive.mpr (by rwa [wt_twist]))
  rcases lt_abs.mp (mem_bad.mp hb) with hp' | hn
  · exact (step b hp').trans (le_abs_self _)
  · have := step (opposite b) (by rw [wt_opposite]; linarith)
    simp only [word_opposite, mul_neg, Finset.sum_neg_distrib] at this
    exact this.trans (neg_le_abs _)

end
end Spencer.Suffix

