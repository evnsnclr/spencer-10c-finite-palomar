module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union

@[expose] public section

/-!
# Enlarging a maximal separated family in order sixteen

All counts refer to actual sign vectors in the full cube.
A retained row may cost 26 additional signings outside its ball.
The unselected rows are charged only for points outside the retained union.
-/
namespace Spencer16.Budget
open Finset
variable {X : Type} [DecidableEq X]

/-- Select a maximal subfamily of pairwise small-overlap balls. -/
theorem select (B : Fin 16 → Finset X) (F : Finset (Fin 16)) :
    ∃ S ⊆ F,
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (B i ∩ B j).card ≤ 500) ∧
      (∀ i ∈ F, i ∉ S → ∃ j ∈ S, 500 < (B i ∩ B j).card) := by
  classical
  let good := fun S : Finset (Fin 16) =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (B i ∩ B j).card ≤ 500
  have hn : (F.powerset.filter good).Nonempty :=
    ⟨∅,mem_filter.2 ⟨empty_mem_powerset F,by simp [good]⟩⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image _ Finset.card hn
  obtain ⟨hSF,hsmall⟩ := mem_filter.1 hS
  have hsub := mem_powerset.1 hSF
  refine ⟨S,hsub,hsmall,?_⟩
  intro i hi hni
  by_contra! h
  have hg : good (insert i S) := by
    intro a ha b hb hab
    rcases mem_insert.1 ha with rfl|ha' <;> rcases mem_insert.1 hb with rfl|hb'
    · contradiction
    · exact h b hb'
    · rw [inter_comm]; exact h a ha'
    · exact hsmall a ha' b hb' hab
  have := hmax (insert i S) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hi hsub),hg⟩)
  rw [card_insert_of_notMem hni] at this
  omega

theorem outside (F B K : Finset X) (h : (F \ B).card ≤ 26)
    (D : ℕ) (hd : B.card + 26 ≤ (B ∩ K).card + D) : (F \ K).card ≤ D := by
  have hs : F \ K ⊆ (F \ B) ∪ (B \ K) := by
    intro x hx
    simp only [mem_sdiff,mem_union] at *
    tauto
  have ht := (card_le_card hs).trans (card_union_le _ _)
  have hu : (B \ K).card + (B ∩ K).card = B.card := card_sdiff_add_card_inter _ _
  omega

theorem append (F : Fin 16 → Finset X) (S : Finset (Fin 16)) (K : Finset X) (D : ℕ)
    (hs : ∀ i ∈ S, (F i \ K).card ≤ 26)
    (hu : ∀ i ∉ S, (F i \ K).card ≤ D) :
    (univ.biUnion F).card ≤ K.card + 26*S.card + D*(16-S.card) := by
  let G := fun i => F i \ K
  have hsub : univ.biUnion F ⊆ K ∪ S.biUnion G ∪ (univ \ S).biUnion G := by
    intro x hx
    obtain ⟨i,_,hxi⟩ := mem_biUnion.mp hx
    by_cases hk : x ∈ K
    · exact mem_union_left _ (mem_union_left _ hk)
    have hg : x ∈ G i := mem_sdiff.mpr ⟨hxi,hk⟩
    by_cases hi : i ∈ S
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hg⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩,hg⟩)
  have bs : (S.biUnion G).card ≤ 26*S.card := by
    refine card_biUnion_le.trans ?_
    have hb : ∀ i ∈ S, (G i).card ≤ 26 := hs
    exact (sum_le_sum hb).trans_eq (by simp [mul_comm])
  have bu : ((univ \ S).biUnion G).card ≤ D*(16-S.card) := by
    refine card_biUnion_le.trans ?_
    have hb : ∀ i ∈ (univ \ S), (G i).card ≤ D :=
      fun i hi => hu i (mem_sdiff.mp hi).2
    apply (sum_le_sum hb).trans_eq
    rw [sum_const,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    simp [mul_comm]
  have h₁ := card_union_le K (S.biUnion G)
  have h₂ := card_union_le (K ∪ S.biUnion G) ((univ \ S).biUnion G)
  have h₃ := card_le_card hsub
  omega

end Spencer16.Budget
