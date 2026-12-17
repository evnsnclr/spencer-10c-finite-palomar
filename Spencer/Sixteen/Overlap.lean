module

public import Spencer.Sixteen.BudgetBase
public import Spencer.Sixteen.Bounds

@[expose] public section

/-! The extra overlap from two further retained balls. -/
namespace Spencer16.Budget
open Finset
variable {X Y : Type} [DecidableEq X] {C : Y → Finset X} {f : Y → Bool}

theorem gain_two (A B D K : Finset X) (hb : B ⊆ K) (hd : D ⊆ K) :
    (A ∩ B).card + (A ∩ D).card ≤ (A ∩ K).card + (A ∩ B ∩ D).card := by
  have hs : (A ∩ B) ∪ (A ∩ D) ⊆ A ∩ K := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact inter_subset_inter (Subset.refl _) hb h
    · exact inter_subset_inter (Subset.refl _) hd h
  have hc := card_union_add_card_inter (A ∩ B) (A ∩ D)
  have he : (A ∩ B) ∩ (A ∩ D) = A ∩ B ∩ D := by
    ext x
    simp only [mem_inter]
    tauto
  rw [he] at hc
  exact hc.ge.trans (Nat.add_le_add_right (card_le_card hs) _)

theorem gain_three (A B D E K : Finset X) (hb : B ⊆ K) (hd : D ⊆ K) (he : E ⊆ K) :
    (A ∩ B).card + (A ∩ D).card + (A ∩ E).card ≤
    (A ∩ K).card + (A ∩ B ∩ D).card + (A ∩ B ∩ E).card + (A ∩ D ∩ E).card := by
  have h₁ := gain_two A B D (B ∪ D) subset_union_left subset_union_right
  have h₂ := gain_two A (B ∪ D) E K (union_subset hb hd) he
  have hsub : A ∩ (B ∪ D) ∩ E ⊆ (A ∩ B ∩ E) ∪ (A ∩ D ∩ E) := by
    intro x hx
    simp only [mem_union,mem_inter] at hx ⊢
    tauto
  have h₃ := (card_le_card hsub).trans (card_union_le _ _)
  omega

theorem neighbor (h : Bounds C f) (a b d e : Y) (K : Finset X)
    (hb : C b ⊆ K) (hd : C d ⊆ K) (he : C e ⊆ K)
    (hab : 500 < (C a ∩ C b).card)
    (hbd : (C b ∩ C d).card ≤ 500) (hbe : (C b ∩ C e).card ≤ 500)
    (hde : (C d ∩ C e).card ≤ 500) : 1290 ≤ (C a ∩ K).card := by
  by_cases ht : 1290 ≤ (C a ∩ C b).card
  · exact ht.trans (card_le_card (inter_subset_inter (Subset.refl _) hb))
  have h₁ := h.large a b hab
  rcases h.gain a b d hab (lt_of_not_ge ht) hbd with h₂|⟨ha,hd'⟩
  · have := gain_two (C a) (C b) (C d) K hb hd
    omega
  rcases h.gain a b e hab (lt_of_not_ge ht) hbe with h₃|⟨ha',he'⟩
  · have := gain_two (C a) (C b) (C e) K hb he
    omega
  have h₄ := h.tiny a d e ha ha' hde
  have := gain_three (C a) (C b) (C d) (C e) K hb hd he
  omega

theorem saved (h : Bounds C f) (c : Fin 16 → Y) (S : Finset (Fin 16))
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (C (c i) ∩ C (c j)).card ≤ 500)
    (a : Y) (j : Fin 16) (hj : j ∈ S) (hp : 500 < (C a ∩ C (c j)).card) :
    1160 ≤ (C a ∩ S.biUnion (C ∘ c)).card ∧
    (3 ≤ S.card → 1290 ≤ (C a ∩ S.biUnion (C ∘ c)).card) := by
  have sub (i : Fin 16) (hi : i ∈ S) : C (c i) ⊆ S.biUnion (C ∘ c) :=
    fun _ hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  refine ⟨(h.large _ _ hp).trans (card_le_card (inter_subset_inter (Subset.refl _) (sub j hj))), ?_⟩
  intro hm
  have hk' : 0 < (S.erase j).card := by rw [card_erase_of_mem hj]; omega
  obtain ⟨k,hk⟩ := card_pos.mp hk'
  obtain ⟨hkj,hkS⟩ := mem_erase.mp hk
  have hl' : 0 < ((S.erase j).erase k).card := by
    rw [card_erase_of_mem hk,card_erase_of_mem hj]
    omega
  obtain ⟨l,hl⟩ := card_pos.mp hl'
  obtain ⟨hlk,hls⟩ := mem_erase.mp hl
  obtain ⟨hlj,hlS⟩ := mem_erase.mp hls
  exact neighbor h a (c j) (c k) (c l) _ (sub j hj) (sub k hkS) (sub l hlS)
    hp (hs j hj k hkS hkj.symm) (hs j hj l hlS hlj.symm) (hs k hkS l hlS hlk.symm)

end Spencer16.Budget
