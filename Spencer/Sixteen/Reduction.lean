module

public import Spencer.Sixteen.Overlap

@[expose] public section

/-! Reduction from arbitrary real exclusions to a union of separated balls. -/
namespace Spencer16.Budget
open Finset
variable {X Y : Type} [DecidableEq X] [Nonempty Y] {C : Y → Finset X} {f : Y → Bool}

def CoreBound (C : Y → Finset X) : Prop :=
  ∀ (B : Fin 16 → Finset X) (S : Finset (Fin 16)), 3 ≤ S.card → S.card ≤ 16 →
    (∀ i ∈ S, ∃ a, B i = C a) →
    (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (B i ∩ B j).card ≤ 500) →
    (S.biUnion B).card + 26*S.card + 3770*(16-S.card) + 286 ≤ 65536

theorem reduce (h : Bounds C f) (core : CoreBound C) (F : Fin 16 → Finset X)
    (hc : ∀ i, (F i).card ≤ 3760 ∨ ∃ a, (F i \ C a).card ≤ 26) :
    (univ.biUnion F).card + 286 ≤ 65536 := by
  classical
  have hchoose (i : Fin 16) : ∃ a : Y, 3760 < (F i).card → (F i \ C a).card ≤ 26 := by
    by_cases hf : 3760 < (F i).card
    · obtain ⟨a,ha⟩ := (hc i).resolve_left (not_le.mpr hf)
      exact ⟨a,fun _ => ha⟩
    exact ⟨Classical.arbitrary Y,fun hi => (hf hi).elim⟩
  choose c hcost using hchoose
  let B := C ∘ c
  let L := univ.filter (fun i => 3760 < (F i).card)
  obtain ⟨S,hS,hs,hmax⟩ := select B L
  let K := S.biUnion B
  have hchosen (i : Fin 16) (hi : i ∈ S) : (F i \ K).card ≤ 26 := by
    have hb : B i ⊆ K := fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
    have hf : F i \ K ⊆ F i \ B i := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h' => (mem_sdiff.mp hx).2 (hb h')⟩
    exact (card_le_card hf).trans (hcost i (mem_filter.mp (hS hi)).2)
  have hunselected (i : Fin 16) (hi : i ∉ S) :
      (F i \ K).card ≤ 3900 ∧ (3 ≤ S.card → (F i \ K).card ≤ 3770) := by
    by_cases hl : 3760 < (F i).card
    · obtain ⟨j,hj,hp⟩ := hmax i (mem_filter.mpr ⟨mem_univ _,hl⟩) hi
      obtain ⟨hp₁,hp₂⟩ := saved h c S hs (c i) j hj hp
      change 1160 ≤ (C (c i) ∩ K).card at hp₁
      change 3 ≤ S.card → 1290 ≤ (C (c i) ∩ K).card at hp₂
      have hsize := h.cardC (c i)
      exact ⟨outside _ _ _ (hcost i hl) _ (by omega),
        fun hm => outside _ _ _ (hcost i hl) _ (by have := hp₂ hm; omega)⟩
    have hsmall : (F i \ K).card ≤ (F i).card := card_le_card sdiff_subset
    omega
  by_cases hm : 3 ≤ S.card
  · have ht := core B S hm (by simpa using S.card_le_univ)
      (fun i _ => ⟨c i,rfl⟩) hs
    have hh := append F S K 3770 hchosen (fun i hi => (hunselected i hi).2 hm)
    exact (Nat.add_le_add_right hh 286).trans ht
  have hsmall := append F S K 3900 hchosen (fun i hi => (hunselected i hi).1)
  have hu : K.card ≤ 5034*S.card := by
    refine card_biUnion_le.trans ?_
    calc
      _ = ∑ _i ∈ S, (5034 : ℕ) := sum_congr rfl fun i _ => h.cardC (c i)
      _ ≤ 5034*S.card := by simp [mul_comm]
  omega

end Spencer16.Budget
