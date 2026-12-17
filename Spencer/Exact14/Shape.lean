module

public import Spencer.Exact14.Walk

@[expose] public section

/-!
# Reduction to eight cells of equal magnitudes

The set of rows with a weak coefficient in a column is a subset of
three rows, encoded by an integer from zero to seven. We sort first by
this integer and then by the relative sign pattern. Four of the eight
cell sizes determine the others, using the three row sums and total.
-/

namespace Spencer.Exact14.Angle
open Finset Spencer14.Profile

def code (v : Vec) : ℕ :=
  (if |v.1| = 2 then 0 else 1) +
  (if |v.2.1| = 2 then 0 else 2) +
  (if |v.2.2| = 2 then 0 else 4)

def cell (a b c : Kind) : ℕ → Vec
  | 0 => (2,2,2)
  | 1 => (a.low,2,2)
  | 2 => (2,b.low,2)
  | 3 => (a.low,b.low,2)
  | 4 => (2,2,c.low)
  | 5 => (a.low,2,c.low)
  | 6 => (2,b.low,c.low)
  | _ => (a.low,b.low,c.low)

def body (a b c : Kind) (n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ) : List Vec :=
  List.replicate n₀ (cell a b c 0) ++ List.replicate n₁ (cell a b c 1) ++
  List.replicate n₂ (cell a b c 2) ++ List.replicate n₃ (cell a b c 3) ++
  List.replicate n₄ (cell a b c 4) ++ List.replicate n₅ (cell a b c 5) ++
  List.replicate n₆ (cell a b c 6) ++ List.replicate n₇ (cell a b c 7)

def Shape (a b c : Kind) (n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ) :=
  n₀ + n₁ + n₂ + n₃ + n₄ + n₅ + n₆ + n₇ = 14 ∧
  n₁ + n₃ + n₅ + n₇ = a.weak ∧ n₂ + n₃ + n₆ + n₇ = b.weak ∧
  n₄ + n₅ + n₆ + n₇ = c.weak

def key (v : Vec) := code v * 4 + slot v

def Legal (a b c : Kind) (v : Vec) :=
  (|v.1| = 2 ∨ |v.1| = a.low) ∧ (|v.2.1| = 2 ∨ |v.2.1| = b.low) ∧
  (|v.2.2| = 2 ∨ |v.2.2| = c.low)

lemma code_lt (v : Vec) : code v < 8 := by unfold code; split_ifs <;> decide

lemma cell_code {a b c : Kind} {v : Vec} (h : Legal a b c v) :
    unitVec v = cell a b c (code v) := by
  unfold Legal at h
  unfold unitVec code
  split_ifs <;> simp only [cell, Prod.mk.injEq] <;> omega

lemma code_of_unit {u v : Vec} (h : unitVec u = unitVec v) : code u = code v := by
  simp only [unitVec,Prod.mk.injEq] at h
  simp only [code,h.1,h.2.1,h.2.2]

lemma key_pair {u v : Vec} (h : key u ≤ key v) : code u ≤ code v ∧ bySlot u v := by
  have := slot_lt u
  have := slot_lt v
  unfold key at h
  exact ⟨by omega, fun he => by have := code_of_unit he; omega⟩

lemma hist (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (hb : ∀ i ∈ l, i < 8) :
    l = (List.range 8).flatMap fun i => List.replicate (l.count i) i := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) hs
  · apply List.pairwise_flatMap.mpr
    refine ⟨fun _ _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
    apply List.pairwise_le_range.imp
    intro i j hij x hx y hy
    rw [(List.mem_replicate.mp hx).2,(List.mem_replicate.mp hy).2]
    exact hij
  · apply List.perm_iff_count.mpr
    intro i
    by_cases hi : i < 8
    · rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
      interval_cases i <;> simp [List.count_replicate]
    · rw [List.count_eq_zero.mpr (fun h => hi (hb i h))]
      symm
      apply List.count_eq_zero.mpr
      intro h
      obtain ⟨j,hj,hi'⟩ := List.mem_flatMap.mp h
      exact hi ((List.mem_replicate.mp hi').2.symm ▸ List.mem_range.mp hj)

lemma grouped {a b c : Kind} (l : List Vec)
    (hs : l.Pairwise fun u v => key u ≤ key v) (hl : ∀ v ∈ l, Legal a b c v) :
    ∃ n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇, l.map unitVec = body a b c n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ := by
  let X := l.map code
  have hp : X.Pairwise (· ≤ ·) := List.pairwise_map.mpr (hs.imp fun h => (key_pair h).1)
  have hb (i : ℕ) (hi : i ∈ X) : i < 8 := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hi
    exact code_lt v
  have he : l.map unitVec = X.map (cell a b c) := by
    rw [show X = l.map code from rfl,List.map_map]
    exact List.map_congr_left fun v h => cell_code (hl v h)
  refine ⟨X.count 0,X.count 1,X.count 2,X.count 3,X.count 4,X.count 5,X.count 6,X.count 7,?_⟩
  rw [he]
  conv => lhs; rw [hist X hp hb, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp [body]

def weakCount (f : Vec → ℤ) (l : List Vec) :=
  (l.map fun v => if f v = 2 then 0 else 1).sum

lemma matrix_counts (A B C : Template) :
    weakCount Prod.fst ((matrix A B C).map unitVec) = A.kind.weak ∧
    weakCount (fun v => v.2.1) ((matrix A B C).map unitVec) = B.kind.weak ∧
    weakCount (fun v => v.2.2) ((matrix A B C).map unitVec) = C.kind.weak := by
  have aux (X : Template) : (∑ i, if |X.row i| = 2 then 0 else 1) = X.kind.weak := by
    simpa only [Finset.card_filter, ne_eq, ite_not] using X.count
  simp only [weakCount, matrix,List.map_map,Function.comp_def, Finset.sum_map_toList,
    unitVec,column]
  exact ⟨aux A,aux B,aux C⟩

lemma derive_shape {a b c : Kind} {n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ} {l : List Vec}
    (he : l = body a b c n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇) (hl : l.length = 14)
    (h : weakCount Prod.fst l = a.weak ∧ weakCount (fun v => v.2.1) l = b.weak ∧
      weakCount (fun v => v.2.2) l = c.weak) :
    Shape a b c n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ := by
  subst l
  have ne (k : Kind) : k.low ≠ 2 := by cases k <;> decide
  simp [weakCount,body,cell,ne] at h hl
  unfold Shape
  omega

def Shapes (a b c : Kind) := ∀ n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇,
  Shape a b c n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ →
    run a b c (body a b c n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇) = true

theorem enough (a b c : Kind) (H : Shapes a b c) : Case a b c := by
  apply reduce
  intro A B C hA hB hC hd
  subst a; subst b; subst c
  let f := fun x y : Vec => decide (key x ≤ key y)
  let l := ((matrix A B C).map canon).mergeSort f
  have hp : l.Perm ((matrix A B C).map canon) := List.mergeSort_perm _ _
  have hu (v : Vec) (hv : v ∈ l) : Positive v ∧ Legal A.kind B.kind C.kind v := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (hp.subset hv)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    refine ⟨canon_pos _, ?_⟩
    rcases canon_spec (column A.row B.row C.row i) with h|h
    · rw [h]
      exact ⟨A.legal i,B.legal i,C.legal i⟩
    · rw [h]
      simp only [Legal,Prod.fst_neg,Prod.snd_neg,abs_neg]
      exact ⟨A.legal i,B.legal i,C.legal i⟩
  have hs : l.Pairwise (fun u v => key u ≤ key v) := by
    have ht (x y z : Vec) : f x y → f y z → f x z := by
      simp only [f, decide_eq_true_eq]
      exact le_trans
    have ht' (x y : Vec) : f x y || f y x := by
      simp only [f, Bool.or_eq_true, decide_eq_true_eq]
      exact le_total _ _
    simpa only [f,decide_eq_true_eq] using List.pairwise_mergeSort ht ht' ((matrix A B C).map canon)
  have hl : l.length = 14 := hp.length_eq.trans (by simp [matrix_length])
  obtain ⟨n₀,n₁,n₂,n₃,n₄,n₅,n₆,n₇,he⟩ := grouped l hs (fun v hv => (hu v hv).2)
  have hm : (l.map unitVec).Perm ((matrix A B C).map unitVec) := by
    simpa only [List.map_map,Function.comp_def,unit_canon] using hp.map unitVec
  have hw (g : Vec → ℤ) : weakCount g (l.map unitVec) =
      weakCount g ((matrix A B C).map unitVec) := (hm.map _).sum_eq
  have hsh := derive_shape he (by simp [hl]) (by rw [hw,hw,hw]; exact matrix_counts A B C)
  have hr : run A.kind B.kind C.kind (l.map unitVec) = true := by
    rw [he]
    exact H _ _ _ _ _ _ _ _ hsh
  have hv (i : ℕ) : votes i l = votes i (matrix A B C) := (votes_perm i hp).trans (votes_canon _ _)
  have ho : Ordered l A.kind B.kind C.kind := by
    rw [Ordered,hv,hv,hv,hv]
    exact hd
  apply matrix_ok
  rw [← good_map _ _ _ _ canon canon_spec, ← good_perm _ _ _ hp]
  exact run_ok hl (fun v h => (hu v h).1) (hs.imp fun h => (key_pair h).2) ho hr

end Spencer.Exact14.Angle
