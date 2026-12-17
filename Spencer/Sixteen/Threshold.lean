module

public import Spencer.Sixteen.Profile

@[expose] public section

/-!
A sorted row is bounded by its first eight weights and its ninth weight.
Seven remaining weights can each add at most one minus the ninth weight.
For each positive profile the first-eight dot product must then exceed
the ninth weight times a specified integer. The same observation applied
to sums and differences gives exact incompatibility tests.
-/

namespace Spencer16.Row
open Finset Spencer.Suffix

/-- A suffix inequality, allowing the empty suffix. -/
def test (h : ℤ) (x : List ℤ) := decide (h < 0) || high h x

def single (p : Prof) := test (7 - p.2) p.1

def joint (p q : Prof) := test (14 - p.2 - q.2) (plus p.1 q.1)

def diff (p q : Prof) := test (q.2 - p.2) (minus p.1 q.1)

def eligible (q : Prof) (p : Prof) := single p && joint p q

def vector (p : Prof) : Fin 8 → ℤ := fun i => p.1.getD i.val 0

theorem vector_ofFn (z : Fin 8 → ℤ) (q : ℤ) :
    vector (List.ofFn z,q) = z := by
  funext i
  simp only [vector,List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos i.isLt, Option.getD_some,Fin.eta]

theorem ofFn_vector {p : Prof} (hp : p.1.length = 8) : List.ofFn (vector p) = p.1 := by
  apply List.ext_getElem
  · simp [hp]
  · intro i hi hi'
    rw [List.getElem_ofFn]
    simp [vector,List.getD_eq_getElem?_getD,hi']

structure Data where
  u : Fin 8 → ℝ
  t : ℝ
  mono : Monotone u
  nn : ∀ i, 0 ≤ u i
  bound : ∀ i, u i ≤ t
  tn : 0 ≤ t

namespace Data

def passes (d : Data) (p : Prof) : Prop :=
  p.1.length = 8 ∧ d.t * (↑(7 - p.2 : ℤ) : ℝ) < wt d.u (vector p)

noncomputable def cost (d : Data) (p : Prof) : ℕ := by
  classical
  exact if d.passes p then 1 else 0

variable (d : Data)

theorem necessary (h : ℤ) (z : Fin 8 → ℤ) (hz : d.t * h < wt d.u z) :
    test h (List.ofFn z) = true := by
  unfold test
  by_cases hh : h < 0
  · simp [hh]
  · have hn : 0 ≤ h := not_lt.mp hh
    have hhigh : high h (List.ofFn z) = true := by
      by_contra! hf
      exact hz.not_ge (wt_le hn d.tn d.mono d.nn d.bound (by simpa using hf))
    simp only [hhigh,Bool.or_true]

theorem one {p : Prof} (hp : d.passes p) : single p = true := by
  simpa only [single,ofFn_vector hp.1] using d.necessary _ _ hp.2

theorem pair {p q : Prof} (hp : d.passes p) (hq : d.passes q) : joint p q = true := by
  have h : d.t * (↑(14 - p.2 - q.2 : ℤ) : ℝ) < wt d.u (vector p + vector q) := by
    rw [wt_add]
    have := add_lt_add hp.2 hq.2
    push_cast at this ⊢
    linarith
  simpa only [joint,← plus_ofFn,ofFn_vector hp.1,ofFn_vector hq.1] using d.necessary _ _ h

theorem difference {p q : Prof} (hp : d.passes p) (hl : q.1.length = 8) (hq : ¬ d.passes q) :
    diff p q = true := by
  have h : d.t * (↑(q.2 - p.2) : ℝ) < wt d.u (vector p - vector q) := by
    rw [wt_sub]
    have hu : wt d.u (vector q) ≤ d.t * (↑(7 - q.2 : ℤ) : ℝ) :=
      le_of_not_gt fun h => hq ⟨hl,h⟩
    have hx := hp.2
    push_cast at hx hu ⊢
    linarith
  simpa only [diff,← minus_ofFn,ofFn_vector hp.1,ofFn_vector hl] using d.necessary _ _ h

theorem cost_le (p : Prof) : d.cost p ≤ 1 := by
  unfold cost
  split <;> decide

theorem cost_incompatible (p q : Prof) (h : joint p q = false) :
    d.cost p + d.cost q ≤ 1 := by
  classical
  unfold cost
  split_ifs with hp hq
  · simp [d.pair hp hq] at h
  all_goals decide

theorem cost_missing {q : Prof} (hq : d.passes q) (p : Prof)
    (h : eligible q p = false) : d.cost p = 0 := by
  unfold cost
  split
  next hp => simp [eligible,d.one hp,d.pair hp hq] at h
  rfl

end Data

noncomputable def fromSorted {w : Fin 16 → ℝ} (hw : Sorted w) : Data where
  u := fun i => w (Fin.castAdd 8 i)
  t := w (Fin.natAdd 8 (0 : Fin 8))
  mono := fun i j h => hw.mono h
  nn := fun i => hw.nonneg _
  bound := fun i => hw.mono (by simp [Fin.le_def])
  tn := hw.nonneg _

theorem split_sum (b : Ω) : (split b).1.sum + (split b).2 = ∑ i, word b i := by
  rw [Fin.sum_univ_add (a := 8) (b := 8)]
  unfold split
  rw [List.sum_ofFn]
  rfl

theorem passes_split {w : Fin 16 → ℝ} (hw : Sorted w) (b : Ω) (hb : 7 < wt w (word b)) :
    (fromSorted hw).passes (split b) := by
  let t := w (Fin.natAdd 8 (0 : Fin 8))
  let x := word (right b)
  have hl : ∀ i : Fin 8, w (Fin.natAdd 8 i) * (x i : ℝ) ≤
      t * x i + (if i = 0 then 0 else 1-t) := by
    intro i
    by_cases hi : i = 0
    · subst i
      simp [t]
    rw [if_neg hi]
    have h₀ : t ≤ w (Fin.natAdd 8 i) := hw.mono (by simp [Fin.le_def])
    have h₁ := hw.le (Fin.natAdd 8 i)
    cases he : right b i <;> simp only [x,word,sgn,he] <;> norm_num at h₀ h₁ ⊢ <;> linarith
  have hh := sum_le_sum (s := univ) (fun i _ => hl i)
  rw [sum_add_distrib,← mul_sum] at hh
  have hc : (∑ i : Fin 8, if i = 0 then (0:ℝ) else 1-t) = 7*(1-t) := by
    simp [Fin.sum_univ_succ]
    ring
  rw [hc] at hh
  refine ⟨by simp [split],?_⟩
  rw [wt,Fin.sum_univ_add (a := 8) (b := 8)] at hb
  change 7 < (∑ i : Fin 8, w (Fin.castAdd 8 i) * (word (left b) i : ℝ)) +
    (∑ i : Fin 8, w (Fin.natAdd 8 i) * (x i : ℝ)) at hb
  unfold split
  rw [vector_ofFn]
  change t * (↑(7 - ∑ i, x i : ℤ) : ℝ) <
    (∑ i : Fin 8, w (Fin.castAdd 8 i) * (word (left b) i : ℝ))
  push_cast
  linarith

end Spencer16.Row
