module

public import Spencer.Exact14.Votes
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Choosing row signs and the order of equal types

A maximizer of the score has the required restrictions on the weighted
column counts. Permuting two rows of the same type and flipping any row
preserves the truth of the triple inequality.
-/

namespace Spencer.Exact14.Angle
open Finset Spencer14.Profile

def Sol (A B C : Template) : Prop :=
  TripleBound weight A.kind B.kind C.kind
    (A.set ∩ B.set).card (A.set ∩ C.set).card (B.set ∩ C.set).card
    (A.set ∩ B.set ∩ C.set).card

lemma sol_xy (A B C : Template) : Sol B A C ↔ Sol A B C := by
  unfold Sol TripleBound
  rw [inter_comm B.set A.set]
  simp only [gain_swap B.kind A.kind C.kind,weight_comm B.kind A.kind,
    add_comm, add_left_comm, add_assoc]

lemma sol_yz (A B C : Template) : Sol A C B ↔ Sol A B C := by
  unfold Sol TripleBound
  rw [inter_comm C.set B.set,inter_assoc A.set C.set B.set,inter_comm C.set B.set,
    ← inter_assoc]
  simp only [gain_swap' A.kind C.kind B.kind,weight_comm C.kind B.kind,
    add_comm,add_assoc]

def neg (A : Template) : Template where
  kind := A.kind
  row := -A.row
  legal := by simpa using A.legal
  count := by simpa using A.count

lemma neg_set (A : Template) : (neg A).set = A.set := by
  ext b
  simp only [Template.set, neg, mem_event, Pi.neg_apply, neg_mul, sum_neg_distrib, abs_neg]

lemma sol_yneg (A B C : Template) : Sol A (neg B) C ↔ Sol A B C := by
  unfold Sol
  rw [neg_set]
  rfl

lemma sol_zneg (A B C : Template) : Sol A B (neg C) ↔ Sol A B C := by
  unfold Sol
  rw [neg_set]
  rfl

def score (a b c : Kind) (u v w _t : ℕ) :=
  if a = b ∧ b = c then 3*u+2*v+w
  else if a = b then 2*u+v+w
  else 60000*(u+v)+u

def rank (a b c : Kind) (l : List Vec) :=
  score a b c (votes 0 l) (votes 1 l) (votes 2 l) (votes 3 l)

lemma rank_bound (a b c : Kind) (l : List Vec) (hl : l.length = 14) :
    rank a b c l ≤ 7000000000 := by
  have h1 := votes_bound 0 l
  have h2 := votes_bound 1 l
  have h3 := votes_bound 2 l
  rw [hl] at h1 h2 h3
  unfold rank score
  split_ifs <;> omega

lemma rank_map {a b c : Kind} {l : List Vec} {f : Vec → Vec} {i j k m : ℕ}
    (h : ∀ v ∈ l, Four f i j k m v) :
    rank a b c (l.map f) = score a b c (votes i l) (votes j l) (votes k l) (votes m l) := by
  obtain ⟨h1,h2,h3,h4⟩ := votes_four h
  rw [rank,h1,h2,h3,h4]

lemma best (a b c : Kind) (u v w t : ℕ) (hu : u ≤ 57344)
    (h₁ : a=b → score a b c u v t w ≤ score a b c u v w t)
    (h₂ : b=c → score a b c u w v t ≤ score a b c u v w t)
    (h₃ : a=b → score a b c v u w t ≤ score a b c u v w t)
    (h₄ : score a b c w t u v ≤ score a b c u v w t)
    (h₅ : score a b c v u t w ≤ score a b c u v w t) :
    admissible a b c u v w t = true := by
  by_cases hab : a = b
  · specialize h₁ hab
    specialize h₃ hab
    by_cases hbc : b = c
    · specialize h₂ hbc
      simp [score,admissible,hab,hbc,Nat.ble_eq] at h₁ h₂ h₃ ⊢
      omega
    · simp [score,admissible,hab,hbc,Nat.ble_eq] at h₁ h₃ h₄ ⊢
      omega
  · simp [score,admissible,hab,Nat.ble_eq] at h₄ h₅ ⊢
    omega

def Case (a b c : Kind) := ∀ A B C : Template, A.kind = a → B.kind = b → C.kind = c → Sol A B C

def Ordered (l : List Vec) (a b c : Kind) :=
  admissible a b c (votes 0 l) (votes 1 l) (votes 2 l) (votes 3 l) = true

theorem reduce (a b c : Kind) (H : ∀ A B C : Template,
    A.kind = a → B.kind = b → C.kind = c → Ordered (matrix A B C) a b c → Sol A B C) :
    Case a b c := by
  intro X Y Z hx hy hz
  by_contra h
  let S : Set ℕ := {n | ∃ A B C : Template, A.kind = a ∧ B.kind = b ∧ C.kind = c ∧
    ¬Sol A B C ∧ rank a b c (matrix A B C) = n}
  have hne : S.Nonempty := ⟨_,X,Y,Z,hx,hy,hz,h,rfl⟩
  have hbd : BddAbove S := by
    refine ⟨7000000000,?_⟩
    rintro n ⟨A,B,C,_,_,_,_,rfl⟩
    exact rank_bound _ _ _ _ (matrix_length A B C)
  obtain ⟨A,B,C,hA,hB,hC,hbad,hs⟩ := Nat.sSup_mem hne hbd
  have hm (U V W : Template) (hu : U.kind = a) (hv : V.kind = b) (hw : W.kind = c)
      (hb : ¬Sol U V W) :
      rank a b c (matrix U V W) ≤ rank a b c (matrix A B C) :=
    hs.symm ▸ le_csSup hbd (show rank a b c (matrix U V W) ∈ S from ⟨U,V,W,hu,hv,hw,hb,rfl⟩)
  have all (v : Vec) (h : v ∈ matrix A B C) := four_of_small v (matrix_small A B C v h)
  have xy : matrix B A C = (matrix A B C).map xySwap := by
    rw [matrix,matrix,List.map_map]
    rfl
  have yz : matrix A C B = (matrix A B C).map yzSwap := by
    rw [matrix,matrix,List.map_map]
    rfl
  have ny : matrix A (neg B) C = (matrix A B C).map yNeg := by
    rw [matrix,matrix,List.map_map]
    rfl
  have nz (U V : Template) : matrix U V (neg C) = (matrix U V C).map zNeg := by
    rw [matrix,matrix,List.map_map]
    rfl
  apply hbad
  refine H A B C hA hB hC (best a b c _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simpa only [matrix_length] using votes_bound 0 (matrix A B C)
  · intro e
    have hh := hm B A C (hB.trans e.symm) (hA.trans e) hC (mt (sol_xy A B C).mp hbad)
    rwa [xy, rank_map (fun v h => (all v h).1)] at hh
  · intro e
    have hh := hm A C B hA (hC.trans e.symm) (hB.trans e) (mt (sol_yz A B C).mp hbad)
    rwa [yz, rank_map (fun v h => (all v h).2.1)] at hh
  · intro e
    have hh := hm B A (neg C) (hB.trans e.symm) (hA.trans e) hC
      (mt (sol_zneg B A C).mp (mt (sol_xy A B C).mp hbad))
    obtain ⟨h1,h2,h3,h4⟩ := votes_four (fun v h => (all v h).1)
    rw [nz,rank_map (fun v h => (four_of_small v (matrix_small B A C v h)).2.2.2),
      xy,h1,h2,h3,h4] at hh
    exact hh
  · have hh := hm A (neg B) C hA hB hC (mt (sol_yneg A B C).mp hbad)
    rwa [ny,rank_map (fun v h => (all v h).2.2.1)] at hh
  · have hh := hm A B (neg C) hA hB hC (mt (sol_zneg A B C).mp hbad)
    rwa [nz,rank_map (fun v h => (all v h).2.2.2)] at hh

end Spencer.Exact14.Angle
