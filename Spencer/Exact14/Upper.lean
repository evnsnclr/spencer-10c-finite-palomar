module

public import Spencer.Exact14.Budget
public import Spencer.Exact14.Rows
public import Spencer.Exact14.Weights
public import Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section

/-!
# The order-fourteen union bound at discrepancy six

All template costs refer to the full sign cube. The final rounding step
uses the fixed-point-free involution exchanging a word with its opposite.
-/
set_option autoImplicit false
namespace Spencer.Exact14
open Finset Suffix

def TripleFacts : Prop :=
  ∀ A B C : Template, TripleBound weight A.kind B.kind C.kind
    (A.set ∩ B.set).card (A.set ∩ C.set).card (B.set ∩ C.set).card
    (A.set ∩ B.set ∩ C.set).card

theorem excluded_lt (ht : TripleFacts)
    (A : Matrix (Fin 14) (Fin 14) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    (univ.biUnion fun i => bad (A i) 6).card < 16312 := by
  choose F hf hb using (fun i => classify (A i) (ha i))
  exact Budget.excluded (fun i => (F i).set) (fun i => bad (A i) 6) univ
    (by simp) (fun i => (F i).kind) weight weight_le
    (fun i j k => ht (F i) (F j) (F k)) hf hb

theorem even_exclusions (A : Matrix (Fin 14) (Fin 14) ℝ) :
    ∃ n : ℕ, (univ.biUnion fun i => bad (A i) 6).card = n + n := by
  let U := univ.biUnion fun i => bad (A i) 6
  have he (b : Cube) : opposite b ∈ U ↔ b ∈ U := by
    simp only [U,mem_biUnion,mem_bad,wt_opposite,abs_neg]
  let p : Cube → Prop := fun b => b 0 = true
  have hm : (U.filter p).card = (U.filter fun b => ¬p b).card := by
    refine card_bij (fun b _ => opposite b) ?_ ?_ ?_
    · intro b hb
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(he b).mpr h₁,by simp [p,opposite] at h₂ ⊢; exact h₂⟩
    · intro b _ c _ hbc
      exact opposite_injective 14 hbc
    · intro b hb
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
      refine ⟨opposite b,mem_filter.mpr ⟨(he b).mpr h₁,?_⟩,?_⟩
      · simp [p,opposite] at h₂ ⊢
        exact h₂
      · funext j; simp [opposite]
  refine ⟨(U.filter p).card,?_⟩
  have hs := card_filter_add_card_filter_not (s := U) p
  rw [← hm] at hs
  exact hs.symm

theorem seventy_four_of_triples (ht : TripleFacts)
    (A : Matrix (Fin 14) (Fin 14) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    74 ≤ (univ.filter fun b : Cube =>
      ∀ i, |∑ j, A i j * (if b j then 1 else -1)| ≤ 6).card := by
  have hh := excluded_lt ht A ha
  obtain ⟨n,hn⟩ := even_exclusions A
  let U := univ.biUnion fun i => bad (A i) 6
  have hu : U.card ≤ 16310 := by unfold U; omega
  have hsub : (univ \ U) ⊆ (univ.filter fun b : Cube =>
      ∀ i, |∑ j, A i j * (if b j then 1 else -1)| ≤ 6) := by
    intro b hb
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    by_contra! hi
    apply (mem_sdiff.mp hb).2
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_bad.mpr ?_⟩
    simpa only [wt,word,sgn,apply_ite Int.cast,Int.cast_one,Int.cast_neg] using hi
  apply le_trans _ (card_le_card hsub)
  rw [card_sdiff_of_subset (subset_univ _)]
  have hsize : (univ : Finset Cube).card = 16384 := by simp [Cube]
  omega

theorem real_upper_of_triples (ht : TripleFacts)
    (A : Matrix (Fin 14) (Fin 14) ℝ) (ha : ∀ i j, |A i j| ≤ 1) :
    ∃ x : Fin 14 → ℝ, (∀ j, x j = 1 ∨ x j = -1) ∧ ∀ i, |∑ j, A i j * x j| ≤ 6 := by
  obtain ⟨b,hb⟩ := card_pos.mp ((by decide : 0 < 74).trans_le (seventy_four_of_triples ht A ha))
  refine ⟨fun j => if b j then 1 else -1, ?_,(mem_filter.mp hb).2⟩
  intro j
  by_cases hj : b j = true <;> simp [hj]

end Spencer.Exact14
