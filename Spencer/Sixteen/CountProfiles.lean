module

public import Spencer.Sixteen.Profile

@[expose] public section

/-!
# Multiplicities for prefix and tail profiles

The first eight signs are listed individually. Permuting the 256 tail
sums proves the nine advertised binomial multiplicities simultaneously.
-/

namespace Spencer16.Row
open Finset Spencer.Suffix

private def separate : Ω ≃ (Fin 8 → Bool) × (Fin 8 → Bool) where
  toFun x := (left x,right x)
  invFun x := Fin.append x.1 x.2
  left_inv b := Fin.append_castAdd_natAdd (m := 8) (n := 8) (f := b)
  right_inv x := Prod.ext (funext (Fin.append_left x.1 x.2))
    (funext (Fin.append_right x.1 x.2))

private lemma prefix_sum (f : List ℤ → ℕ) (n : ℕ) (z : List ℤ) :
    (∑ b : Fin n → Bool, f (List.ofFn (word b) ++ z)) =
      ((prefixes n z).map f).sum := by
  induction n generalizing z with
  | zero => simp [prefixes]
  | succ n ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool,prefixes,List.map_append,List.sum_append,← ih,← ih]
    have aux (c : Bool) (b : Fin n → Bool) :
        List.ofFn (word ((Fin.snocEquiv (fun _ : Fin (n+1) => Bool)) (c,b))) ++ z =
          List.ofFn (word b) ++ (sgn c :: z) := by
      change List.ofFn (word (Fin.snoc (α := fun _ : Fin (n+1) => Bool) b c)) ++ z = _
      rw [List.ofFn_succ']
      simp only [word, Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append, List.append_assoc,
        List.singleton_append]
      rfl
    simp only [aux,sgn,Bool.false_eq_true,↓reduceIte]

private def tails (qs : List (ℤ × ℕ)) :=
  qs.flatMap fun q => List.replicate q.2 q.1

set_option maxHeartbeats 3000000 in
private lemma tail_perm :
    ((prefixes 8 []).map List.sum).Perm (tails tailCounts) := by
  decide +kernel

private lemma tail_expand (f : ℤ → ℕ) (qs : List (ℤ × ℕ)) :
    ((tails qs).map f).sum = (qs.map fun q => q.2 * f q.1).sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [tails,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_replicate,List.sum_replicate,smul_eq_mul,List.map_cons,List.sum_cons] at *
    exact congrArg (_ + ·) ih

private lemma tail_sum (f : ℤ → ℕ) :
    (∑ b : Fin 8 → Bool, f (∑ j, word b j)) =
      (tailCounts.map fun q => q.2 * f q.1).sum := by
  have h := prefix_sum (fun x => f x.sum) 8 []
  simp only [List.append_nil,List.sum_ofFn] at h
  rw [h,← tail_expand,← (tail_perm.map f).sum_eq,List.map_map]
  rfl

private lemma expand (cost : Prof → ℕ) (xs : List (List ℤ)) :
    (xs.map fun x => (tailCounts.map fun q => q.2 * cost (x,q.1)).sum).sum =
      ((xs.flatMap fun x => tailCounts.map fun q => ((x,q.1),q.2)).map
        fun p => p.2 * cost p.1).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
      List.sum_append,List.map_map,ih]
    rfl

theorem sum_profiles (cost : Prof → ℕ) :
    (∑ b : Ω, cost (split b)) = (profiles.map (fun p => p.2 * cost p.1)).sum := by
  let F := fun q : (Fin 8 → Bool) × (Fin 8 → Bool) =>
    cost (List.ofFn (word q.1), ∑ j, word q.2 j)
  change (∑ b : Ω, F (separate b)) = _
  rw [separate.sum_comp,Fintype.sum_prod_type]
  have ht (x : Fin 8 → Bool) :
      (∑ y : Fin 8 → Bool, F (x,y)) =
        (tailCounts.map fun q => q.2 * cost (List.ofFn (word x),q.1)).sum :=
    tail_sum (fun s => cost (List.ofFn (word x),s))
  simp only [ht]
  have hp := prefix_sum (fun x => (tailCounts.map fun q => q.2 * cost (x,q.1)).sum) 8 []
  simp only [List.append_nil] at hp
  rw [hp,expand]
  rfl

theorem count_profiles (A : Finset Ω) (cost : Prof → ℕ)
    (h : ∀ b ∈ A, 1 ≤ cost (split b)) :
    A.card ≤ (profiles.map (fun p => p.2 * cost p.1)).sum := by
  rw [← sum_profiles]
  calc
    A.card = ∑ _ ∈ A, (1 : ℕ) := by simp
    _ ≤ ∑ b ∈ A, cost (split b) := sum_le_sum h
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) (by intros; omega)

end Spencer16.Row
