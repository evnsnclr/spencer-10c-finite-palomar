module

public import Spencer.Sixteen.MomentsCore

@[expose] public section

/-!
# The order-sixteen budget on the separated subfamily

All counts are on the full sign cube. Each selected row incurs an extra
charge of 26, and each remaining row contributes at most 3770.
-/
set_option autoImplicit false
namespace Spencer16.Moments
open Finset Spencer.Exact14.Moments

theorem light {X I Y : Type} [DecidableEq X] [Fintype X] [DecidableEq I]
    {C : Y → Finset X} {f : Y → Bool} (h : Bounds C f) (B : I → Finset X)
    (S : Finset I) (hlo : 3 ≤ S.card) (hhi : S.card ≤ 16)
    (hc : ∀ i ∈ S, ∃ a, B i = C a)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (B i ∩ B j).card ≤ 500) :
    (S.biUnion B).card + 26*S.card + 3770*(16-S.card) + 286 ≤ 65536 := by
  classical
  obtain ⟨i₀,hi₀⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨a₀,_⟩ := hc i₀ hi₀
  have ha (i : I) : ∃ a, i ∈ S → B i = C a := by
    by_cases hi : i ∈ S
    · obtain ⟨a,he⟩ := hc i hi
      exact ⟨a,fun _ => he⟩
    · exact ⟨a₀,fun e => (hi e).elim⟩
  choose A hA using ha
  have hb (i : I) (hi : i ∈ S) : (B i).card = 5034 := by rw [hA i hi,h.cardC]
  let g (i : I) := f (A i)
  have hp : pairs S (base g) ≤ pairs S (fun i j => pairCard B i j) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    split_ifs
    · dsimp only [pairCard,base,g]
      rw [hA i hi,hA j hj]
      exact_mod_cast h.pair (A i) (A j)
    · exact le_rfl
  have ht := triples_bound B S g (by
    intro i hi j hj l hl hij hil hjl
    have hu := h.third (A i) (A j) (A l)
      (by rw [← hA i hi,← hA j hj]; exact hs i hi j hj hij)
      (by rw [← hA i hi,← hA l hl]; exact hs i hi l hl hil)
      (by rw [← hA j hj,← hA l hl]; exact hs j hj l hl hjl)
    unfold tripleCard pairCard
    rw [hA i hi,hA j hj,hA l hl]
    exact hu)
  have hn := numeric S.card hlo hhi ((S.biUnion B).card:ℝ) _ _ _ (pairs_base S g) hp ht
    (by have hc₂ := cubic B S 2 hb; norm_num at hc₂; linarith only [hc₂])
    (by have hc₃ := cubic B S 3 hb; norm_num at hc₃; linarith only [hc₃])
    (by have hc₄ := cubic B S 4 hb; norm_num at hc₄; linarith only [hc₄])
  rw [show 16-(S.card:ℝ) = ((16-S.card:ℕ):ℝ) by rw [Nat.cast_sub hhi]; norm_num] at hn
  exact_mod_cast hn

end Spencer16.Moments
