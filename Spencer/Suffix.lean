module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Real rows and integer suffix certificates

For a nonnegative nondecreasing row bounded by one, any weighted sum
above a nonnegative integer threshold forces some unweighted suffix sum
above the same threshold. This applies equally to sums and differences
of sign words. A binary recursion counts *all* assignments passing any
given Boolean test. The equalities relating it to set cardinality and to
weighted sums are proved for arbitrary dimension.
-/

namespace Spencer.Suffix
open Finset

variable {n : ℕ}

/-- The two possible signs. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- Sign vector associated with a binary word. -/
def word (b : Fin n → Bool) : Fin n → ℤ := fun i => sgn (b i)

/-- Existence of a nonempty suffix with sum strictly greater than `h`. -/
def high (h : ℤ) : List ℤ → Bool
  | [] => false
  | a :: z => decide (h < a + z.sum) || high h z

/-- Enumerate signs of the first `n` coordinates, with a fixed tail `z`. -/
def count (p : List ℤ → Bool) : ℕ → List ℤ → ℕ
  | 0, z => if p z then 1 else 0
  | n + 1, z => count p n (1 :: z) + count p n (-1 :: z)

def plus (x y : List ℤ) := List.zipWith (· + ·) x y
def minus (x y : List ℤ) := List.zipWith (· - ·) x y

theorem zip_ofFn (f : ℤ → ℤ → ℤ) (x y : Fin n → ℤ) :
    List.zipWith f (List.ofFn x) (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, List.zipWith_cons_cons, ih]

theorem plus_ofFn (x y : Fin n → ℤ) :
    plus (List.ofFn x) (List.ofFn y) = List.ofFn (x + y) := zip_ofFn _ x y

theorem minus_ofFn (x y : Fin n → ℤ) :
    minus (List.ofFn x) (List.ofFn y) = List.ofFn (x - y) := zip_ofFn _ x y

theorem sum_count (p : List ℤ → Bool) (n : ℕ) (z : List ℤ) :
    (∑ b : Fin n → Bool, if p (List.ofFn (word b) ++ z) then 1 else 0) = count p n z := by
  induction n generalizing z with
  | zero => simp [count]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, count, ← ih, ← ih]
    have aux (c : Bool) (b : Fin n → Bool) :
        List.ofFn (word ((Fin.snocEquiv (fun _ : Fin (n+1) => Bool)) (c,b))) ++ z =
          List.ofFn (word b) ++ (sgn c :: z) := by
      change List.ofFn (word (Fin.snoc (α := fun _ : Fin (n+1) => Bool) b c)) ++ z = _
      rw [List.ofFn_succ']
      simp only [word, Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.append_assoc,
        List.singleton_append]
      rfl
    simp only [aux, sgn, Bool.false_eq_true, ↓reduceIte]

theorem card_test (p : List ℤ → Bool) (n : ℕ) :
    (univ.filter fun b : Fin n → Bool => p (List.ofFn (word b))).card = count p n [] := by
  rw [Finset.card_filter]
  simpa only [List.append_nil] using sum_count p n []

theorem card_of_test {s : Finset (Fin n → Bool)} (p : List ℤ → Bool)
    (hp : ∀ b ∈ s, p (List.ofFn (word b)) = true) :
    s.card ≤ count p n [] := by
  rw [← card_test]
  exact card_le_card fun b hb => mem_filter.mpr ⟨mem_univ _, hp b hb⟩

theorem test_false {p : List ℤ → Bool} (hc : count p n [] = 0) (b : Fin n → Bool) :
    p (List.ofFn (word b)) = false := by
  rw [← card_test, card_eq_zero, filter_eq_empty_iff] at hc
  simpa using hc (mem_univ b)

/-- Weighted sum of an integer vector under a real row. -/
noncomputable def wt (w : Fin n → ℝ) (z : Fin n → ℤ) : ℝ := ∑ i, w i * z i

theorem wt_add (w : Fin n → ℝ) (x y : Fin n → ℤ) :
    wt w (x + y) = wt w x + wt w y := by
  simp [wt, mul_add, sum_add_distrib]

theorem wt_sub (w : Fin n → ℝ) (x y : Fin n → ℤ) :
    wt w (x - y) = wt w x - wt w y := by
  simp [wt, mul_sub, sum_sub_distrib]

/-- Abel summation in recursive form. After subtracting the lightest
weight, all remaining weights are bounded by `t - w 0`. -/
theorem wt_le {h : ℤ} (hh : 0 ≤ h) {w : Fin n → ℝ} {z : Fin n → ℤ} {t : ℝ}
    (ht : 0 ≤ t) (hw : Monotone w) (hw0 : ∀ i, 0 ≤ w i) (hwt : ∀ i, w i ≤ t)
    (hz : high h (List.ofFn z) = false) : wt w z ≤ t * h := by
  induction n generalizing t with
  | zero => simpa [wt] using (mul_nonneg ht (show (0:ℝ) ≤ ↑h by exact_mod_cast hh))
  | succ n ih =>
    rw [List.ofFn_succ, high] at hz
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt, List.sum_ofFn] at hz
    have hsum : (↑(z 0) + ∑ i : Fin n, (↑(z i.succ) : ℝ)) ≤ (h : ℝ) := by
      exact_mod_cast hz.1
    have hfirst := mul_le_mul_of_nonneg_left hsum (hw0 0)
    have htail := ih (w := fun i => w i.succ - w 0) (z := fun i => z i.succ)
      (t := t - w 0) (sub_nonneg.mpr (hwt 0))
      (fun i j hij => sub_le_sub (hw (Fin.succ_le_succ_iff.mpr hij)) le_rfl)
      (fun i => sub_nonneg.mpr (hw (Fin.zero_le _)))
      (fun i => sub_le_sub (hwt i.succ) le_rfl) hz.2
    simp only [wt, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at htail
    rw [wt, Fin.sum_univ_succ]
    linarith

structure Sorted (w : Fin n → ℝ) : Prop where
  mono : Monotone w
  nonneg : ∀ i, 0 ≤ w i
  le : ∀ i, w i ≤ 1

theorem Sorted.test {w : Fin n → ℝ} (hw : Sorted w) (z : Fin n → ℤ) {h : ℤ}
    (hh : 0 ≤ h) (hgt : (h : ℝ) < wt w z) : high h (List.ofFn z) = true := by
  by_contra! he
  have hle := wt_le hh (by norm_num : (0:ℝ) ≤ 1) hw.mono hw.nonneg hw.le (z := z) (by simpa using he)
  exact hgt.not_ge (by simpa using hle)

end Spencer.Suffix

