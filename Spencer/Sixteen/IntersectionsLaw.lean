module

public import Spencer.Sixteen.Bounds
public import Spencer.Fourteen.IntersectionsLaw

@[expose] public section

/-!
# Simultaneous sign sums in order sixteen

Use the same distribution on column lists as in order fourteen. For the
three full sign rows, each column has one of four types up to sign.
-/

namespace Spencer16.Profile
open Finset
open Spencer14.Profile (Vec Test law law_append law_perm step step_neg)

def partialSum (u : Fin 16 → Vec) (S : Finset (Fin 16)) (b : Ω) : Vec :=
  ∑ j ∈ S, if b j then u j else -u j

def total (u : Fin 16 → Vec) (S : Finset (Fin 16)) (f : Test) : ℕ :=
  ∑ b : Ω, f (partialSum u S b)

def flip (i : Fin 16) (b : Ω) : Ω := fun j => if j = i then !(b j) else b j

lemma flip_involutive (i : Fin 16) : Function.Involutive (flip i) := by
  intro b
  funext j
  by_cases hj : j = i <;> simp [flip, hj]

lemma partialSum_flip (u : Fin 16 → Vec) {S : Finset (Fin 16)} {i : Fin 16}
    (hi : i ∉ S) (b : Ω) : partialSum u S (flip i b) = partialSum u S b := by
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [flip, hji]

lemma total_insert (u : Fin 16 → Vec) {S : Finset (Fin 16)} {i : Fin 16}
    (hi : i ∉ S) (f : Test) :
    2 * total u (insert i S) f = total u S (step (u i) f) := by
  let e : Ω ≃ Ω := ⟨flip i, flip i, flip_involutive i, flip_involutive i⟩
  let g := fun b : Ω => f (partialSum u (insert i S) b)
  have h : 2 * total u (insert i S) f = (∑ b, g b) + ∑ b, g (e b) := by
    rw [e.sum_comp g, two_mul]
    rfl
  rw [h, ← sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  change f (partialSum u (insert i S) b) + f (partialSum u (insert i S) (flip i b)) =
    step (u i) f (partialSum u S b)
  have ha (x : Ω) : partialSum u (insert i S) x =
      (if x i then u i else -u i) + partialSum u S x := Finset.sum_insert hi
  rw [ha, ha, partialSum_flip u hi b]
  have hf : flip i b i = !(b i) := by simp [flip]
  rw [hf]
  cases b i <;> simp [step, add_comm]

lemma total_eq_law_aux (u v : Fin 16 → Vec) (hv : ∀ j, v j = u j ∨ v j = -u j)
    (S : Finset (Fin 16)) (f : Test) :
    2 ^ S.card * total u S f = 2 ^ 16 * law (S.toList.map v) f 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    simp [total, partialSum, law, Ω]
  | @insert i S hi ih =>
    have hp : ((insert i S).toList.map v).Perm (S.toList.map v ++ [v i]) := by
      have h := (Finset.toList_insert hi).map v
      simpa using h.trans (List.perm_append_comm (l₁ := [v i]) (l₂ := S.toList.map v))
    have hv' : step (v i) f = step (u i) f := by
      rcases hv i with h|h
      · rw [h]
      · rw [h, step_neg]
    rw [law_perm hp, law_append]
    change _ = 2 ^ 16 * law (S.toList.map v) (step (v i) f) 0
    rw [hv', ← ih, card_insert_of_notMem hi, pow_succ, mul_assoc, total_insert u hi]

lemma total_eq_law (u v : Fin 16 → Vec) (hv : ∀ j, v j = u j ∨ v j = -u j)
    (f : Test) :
    total u univ f = law ((univ : Finset (Fin 16)).toList.map v) f 0 := by
  have h := total_eq_law_aux u v hv univ f
  rw [card_univ, Fintype.card_fin] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 ^ 16) h

def column (r s t : Ω) (j : Fin 16) : Vec := (signOf r j, signOf s j, signOf t j)

lemma partialSum_column (r s t : Ω) (b : Ω) :
    partialSum (column r s t) univ b =
      (∑ j, signOf r j * signOf b j, ∑ j, signOf s j * signOf b j, ∑ j, signOf t j * signOf b j) := by
  have h (j : Fin 16) : (if b j then column r s t j else -column r s t j) =
      (signOf r j * signOf b j, signOf s j * signOf b j, signOf t j * signOf b j) := by
    cases h : b j <;> simp [h, signOf, column]
  simp only [partialSum, h, ← prod_mk_sum]


end Spencer16.Profile
