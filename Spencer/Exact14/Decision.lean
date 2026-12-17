module

public import Spencer.Exact14.Defs

@[expose] public section

/-!
# Branching on a small list of test patterns

A row assigns weight greater than six to a sign pattern only if a suffix
of the pattern sums to more than six. Test a second pattern against the
same threshold. On the yes branch the sum of the two patterns has a
suffix above twelve. On the no branch their difference has a positive
suffix. Each leaf only counts patterns outside one proposed template.
-/

namespace Spencer.Exact14
open Finset Suffix

def Kind.value (k : Kind) (x : List ℤ) :=
  k.low * x.sum + (2-k.low) * (x.drop k.weak).sum

def Kind.miss (k : Kind) (p : List ℤ → Bool) (x : List ℤ) :=
  p x && decide (k.value x ≤ 12)

noncomputable def Kind.loss (k : Kind) (w : Fin 14 → ℝ) :=
  ((positive w 6).filter fun b => k.value (List.ofFn (word b)) ≤ 12).card

inductive Tree
  | leaf (k : Kind)
  | branch (z : Row) (yes no : Tree)

namespace Tree

def yes (p : List ℤ → Bool) (z : Row) (x : List ℤ) :=
  p x && high 12 (plus x (List.ofFn z))

def no (p : List ℤ → Bool) (z : Row) (x : List ℤ) :=
  p x && high 0 (minus x (List.ofFn z))

def Checks : Tree → (List ℤ → Bool) → Prop
  | .leaf k, p => 2 * count (k.miss p) 14 [] ≤ k.extra
  | .branch z l r, p => l.Checks (yes p z) ∧ r.Checks (no p z)

theorem sound (t : Tree) {w : Fin 14 → ℝ} (hw : Sorted w)
    (p : List ℤ → Bool) (hp : ∀ b ∈ positive w 6, p (List.ofFn (word b)) = true)
    (hc : t.Checks p) : ∃ k : Kind, 2 * k.loss w ≤ k.extra := by
  induction t generalizing p with
  | leaf k =>
    refine ⟨k, (Nat.mul_le_mul_left 2 (card_of_test (k.miss p) ?_)).trans hc⟩
    intro b hb
    obtain ⟨hb,hm⟩ := mem_filter.mp hb
    rw [Kind.miss, hp b hb, Bool.true_and, decide_eq_true hm]
  | branch z l r hl hr =>
    rw [Checks] at hc
    by_cases hz : 6 < wt w z
    · refine hl _ ?_ hc.1
      intro b hb
      rw [yes, hp b hb, Bool.true_and, plus_ofFn]
      refine hw.test _ (by decide) ?_
      rw [wt_add]
      norm_num
      linarith [mem_positive.mp hb]
    · refine hr _ ?_ hc.2
      intro b hb
      rw [no, hp b hb, Bool.true_and, minus_ofFn]
      refine hw.test _ (by decide) ?_
      rw [wt_sub]
      norm_num
      linarith [mem_positive.mp hb]

end Tree

theorem result_of_tree (t : Tree) (hc : t.Checks (high 6)) {w : Fin 14 → ℝ}
    (hw : Sorted w) : ∃ k : Kind, 2 * k.loss w ≤ k.extra := by
  refine t.sound hw _ ?_ hc
  intro b hb
  apply hw.test _ (by decide)
  norm_num
  exact mem_positive.mp hb

end Spencer.Exact14
