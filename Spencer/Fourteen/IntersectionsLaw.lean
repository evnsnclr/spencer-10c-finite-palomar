module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Perm.Basic
public import Spencer.Fourteen.IntersectionsDefs

@[expose] public section

/-!
# Counting simultaneous row sums by their column profile

The distribution of three row sums is obtained by averaging over the two
choices at each column. Individual columns may be negated and the columns may
be permuted. A block of equal columns gives a binomial sum.
-/

namespace Spencer14.Profile

open Finset

abbrev Vec := ℤ × ℤ × ℤ
abbrev Test := Vec → ℕ

def step (v : Vec) (f : Test) : Test := fun x => f (v + x) + f (-v + x)
def law (l : List Vec) (f : Test) : Test := l.foldr step f

lemma step_neg (v : Vec) (f : Test) : step (-v) f = step v f := by
  funext x
  simp [step, add_comm]

lemma step_comm (v w : Vec) (f : Test) : step v (step w f) = step w (step v f) := by
  funext x
  simp only [step]
  rw [add_left_comm w v, add_left_comm (-w) v, add_left_comm w (-v), add_left_comm (-w) (-v)]
  omega

lemma law_perm {l l' : List Vec} (p : l.Perm l') (f : Test) : law l f = law l' f :=
  p.foldr_eq' (f := step) (fun x _ y _ z => step_comm y x z) f

lemma law_append (l l' : List Vec) (f : Test) : law (l ++ l') f = law l (law l' f) :=
  List.foldr_append

def partialSum (u : Fin 14 → Vec) (S : Finset (Fin 14)) (b : Ω) : Vec :=
  ∑ j ∈ S, if b j then u j else -u j

def total (u : Fin 14 → Vec) (S : Finset (Fin 14)) (f : Test) : ℕ :=
  ∑ b : Ω, f (partialSum u S b)

def flip (i : Fin 14) (b : Ω) : Ω := fun j => if j = i then !(b j) else b j

lemma flip_involutive (i : Fin 14) : Function.Involutive (flip i) := by
  intro b
  funext j
  by_cases hj : j = i <;> simp [flip, hj]

lemma partialSum_flip (u : Fin 14 → Vec) {S : Finset (Fin 14)} {i : Fin 14}
    (hi : i ∉ S) (b : Ω) : partialSum u S (flip i b) = partialSum u S b := by
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [flip, hji]

lemma total_insert (u : Fin 14 → Vec) {S : Finset (Fin 14)} {i : Fin 14}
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

lemma total_eq_law_aux (u v : Fin 14 → Vec) (hv : ∀ j, v j = u j ∨ v j = -u j)
    (S : Finset (Fin 14)) (f : Test) :
    2 ^ S.card * total u S f = 2 ^ 14 * law (S.toList.map v) f 0 := by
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
    change _ = 2 ^ 14 * law (S.toList.map v) (step (v i) f) 0
    rw [hv', ← ih, card_insert_of_notMem hi, pow_succ, mul_assoc, total_insert u hi]

lemma total_eq_law (u v : Fin 14 → Vec) (hv : ∀ j, v j = u j ∨ v j = -u j)
    (f : Test) :
    total u univ f = law ((univ : Finset (Fin 14)).toList.map v) f 0 := by
  have h := total_eq_law_aux u v hv univ f
  rw [card_univ, Fintype.card_fin] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2 ^ 14) h

def column (r s t : Row) (j : Fin 14) : Vec := (r j, s j, t j)

lemma partialSum_column (r s t : Row) (b : Ω) :
    partialSum (column r s t) univ b =
      (∑ j, r j * signOf b j, ∑ j, s j * signOf b j, ∑ j, t j * signOf b j) := by
  have h (j : Fin 14) : (if b j then column r s t j else -column r s t j) =
      (r j * signOf b j, s j * signOf b j, t j * signOf b j) := by
    cases h : b j <;> simp [h, signOf, column]
  simp only [partialSum, h, ← prod_mk_sum]

/-- A whole block of repeated columns can be integrated exactly at once. -/
def block (v : Vec) (n : ℕ) (f : Test) : Test := fun x =>
  ∑ j ∈ range (n + 1), n.choose j * f (((2 * j : ℤ) - n) • v + x)

lemma block_succ (v : Vec) (n : ℕ) (f : Test) : block v (n+1) f = step v (block v n f) := by
  funext x
  let g := fun j : ℕ => f (((2 * (j : ℤ)) - (↑n + 1)) • v + x)
  have hp (j : ℕ) : f (((2 * (j : ℤ)) - n) • v + (v + x)) = g (j+1) := by
    unfold g
    rw [← add_assoc, ← add_one_zsmul]
    congr 3
    omega
  have hm (j : ℕ) : f (((2 * (j : ℤ)) - n) • v + (-v + x)) = g j := by
    unfold g
    rw [← add_assoc, ← sub_one_zsmul]
    congr 3
    omega
  simp only [block, step, Int.natCast_add, Int.natCast_one, hp, hm]
  change (∑ j ∈ range (n+1+1), (n+1).choose j * g j) =
    (∑ j ∈ range (n+1), n.choose j * g (j+1)) + ∑ j ∈ range (n+1), n.choose j * g j
  rw [sum_range_succ', sum_range_succ' (fun j => n.choose j * g j)]
  simp only [Nat.choose_succ_succ, add_mul, sum_add_distrib, Nat.choose_zero_right, one_mul]
  rw [sum_range_succ (fun j => n.choose (j+1) * g (j+1)), Nat.choose_eq_zero_of_lt (by omega : n < n+1)]
  simp [add_assoc]

lemma law_replicate (v : Vec) (n : ℕ) (f : Test) :
    law (List.replicate n v) f = block v n f := by
  induction n with
  | zero => funext x; simp [law, block]
  | succ n ih =>
    rw [List.replicate_succ, block_succ, ← ih]
    rfl

end Spencer14.Profile
