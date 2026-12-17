module

public import Spencer.Exact14.Engine

@[expose] public section

/-!
# Relative signs and row symmetries

Weights are invariant under permutations and sign changes of rows.
Every column with a zero has weight zero. A nonzero column contributes
to the total of one of the four relative sign patterns.
-/

namespace Spencer.Exact14.Angle
open Finset Spencer14.Profile

def canon (v : Vec) : Vec :=
  if v.1 < 0 ∨ (v.1 = 0 ∧ (v.2.1 < 0 ∨ (v.2.1 = 0 ∧ v.2.2 < 0))) then -v else v

def Positive (v : Vec) : Prop :=
  0 ≤ v.1 ∧ (v.1 = 0 → 0 ≤ v.2.1) ∧ (v.1 = 0 → v.2.1 = 0 → 0 ≤ v.2.2)

lemma canon_spec (v : Vec) : canon v = v ∨ canon v = -v := by unfold canon; split <;> simp

lemma canon_pos (v : Vec) : Positive (canon v) := by
  unfold Positive canon
  split
  · simp only [Prod.fst_neg,Prod.snd_neg]; omega
  · omega

lemma canon_id {v : Vec} (h : Positive v) : canon v = v := by
  unfold Positive at h
  rw [canon,if_neg (by omega)]

def slot (v : Vec) : ℕ :=
  (if v.2.1 < 0 then 2 else 0) + (if v.2.2 < 0 then 1 else 0)

lemma slot_lt (v : Vec) : slot v < 4 := by unfold slot; split_ifs <;> decide

def amount (i : ℕ) (v : Vec) := if slot (canon v) = i then mass v else 0

def votes (i : ℕ) (l : List Vec) := (l.map (amount i)).sum

def unitVec (v : Vec) : Vec := (|v.1|, |v.2.1|, |v.2.2|)

lemma mass_neg (v : Vec) : mass (-v) = mass v := by simp [mass,scale]

lemma mass_unit (v : Vec) : mass (unitVec v) = mass v := by simp [unitVec,mass,scale]

lemma unit_canon (v : Vec) : unitVec (canon v) = unitVec v := by
  rcases canon_spec v with h|h <;> simp [h,unitVec]

lemma votes_canon (i : ℕ) (l : List Vec) : votes i (l.map canon) = votes i l := by
  rw [votes,votes,List.map_map]
  congr 1
  apply List.map_congr_left
  intro v _
  simp only [Function.comp_apply, amount, canon_id (canon_pos v)]
  have hv : mass (canon v) = mass v := by
    rcases canon_spec v with h|h <;> simp [h,mass_neg]
  rw [hv]

lemma votes_perm (i : ℕ) {l r : List Vec} (h : l.Perm r) :
    votes i l = votes i r := (h.map _).sum_eq

lemma votes_le (i : ℕ) (l : List Vec) :
    votes i l ≤ ((l.map unitVec).map mass).sum := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    rw [votes,List.map_cons,List.sum_cons,List.map_cons,List.map_cons,List.sum_cons,mass_unit]
    exact Nat.add_le_add (by unfold amount; split <;> omega) ih

def Small (v : Vec) : Prop := |v.1| ≤ 2 ∧ |v.2.1| ≤ 2 ∧ |v.2.2| ≤ 2

def xySwap (v : Vec) : Vec := (v.2.1,v.1,v.2.2)
def yzSwap (v : Vec) : Vec := (v.1,v.2.2,v.2.1)
def yNeg (v : Vec) : Vec := (v.1,-v.2.1,v.2.2)
def zNeg (v : Vec) : Vec := (v.1,v.2.1,-v.2.2)

def Four (f : Vec → Vec) (i j k m : ℕ) (v : Vec) : Prop :=
  amount 0 (f v) = amount i v ∧ amount 1 (f v) = amount j v ∧
  amount 2 (f v) = amount k v ∧ amount 3 (f v) = amount m v

instance (f : Vec → Vec) (i j k m : ℕ) (v : Vec) : Decidable (Four f i j k m v) := by
  unfold Four
  infer_instance

abbrev AllFour (v : Vec) :=
  Four xySwap 0 1 3 2 v ∧ Four yzSwap 0 2 1 3 v ∧
  Four yNeg 2 3 0 1 v ∧ Four zNeg 1 0 3 2 v

set_option maxHeartbeats 1000000 in
lemma four_table : ∀ i ∈ range 5, ∀ j ∈ range 5, ∀ k ∈ range 5,
    AllFour ((i:ℤ)-2,(j:ℤ)-2,(k:ℤ)-2) := by decide +kernel

lemma four_of_small (v : Vec) (hv : Small v) : AllFour v := by
  rcases v with ⟨x,y,z⟩
  simp only [Small,abs_le] at hv
  have h := four_table (x+2).toNat (mem_range.mpr (by omega))
    (y+2).toNat (mem_range.mpr (by omega)) (z+2).toNat (mem_range.mpr (by omega))
  rwa [show ((x+2).toNat:ℤ)-2 = x by omega, show ((y+2).toNat:ℤ)-2 = y by omega,
    show ((z+2).toNat:ℤ)-2 = z by omega] at h

lemma votes_four {f : Vec → Vec} {i j k m : ℕ} {l : List Vec}
    (h : ∀ v ∈ l, Four f i j k m v) :
    votes 0 (l.map f) = votes i l ∧ votes 1 (l.map f) = votes j l ∧
    votes 2 (l.map f) = votes k l ∧ votes 3 (l.map f) = votes m l := by
  have aux (u v : ℕ) (he : ∀ x ∈ l, amount u (f x) = amount v x) :
      votes u (l.map f) = votes v l := by
    rw [votes,votes,List.map_map]
    exact congrArg List.sum (List.map_congr_left he)
  exact ⟨aux _ _ fun x hx => (h x hx).1, aux _ _ fun x hx => (h x hx).2.1,
    aux _ _ fun x hx => (h x hx).2.2.1, aux _ _ fun x hx => (h x hx).2.2.2⟩

lemma matrix_small (A B C : Template) : ∀ v ∈ matrix A B C, Small v := by
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  have aux (E : Template) : |E.row i| ≤ 2 := by
    have h : E.kind.low ≤ 2 := by cases E.kind <;> decide
    rcases E.legal i with he|he <;> omega
  exact ⟨aux A, aux B, aux C⟩

lemma votes_bound (i : ℕ) (l : List Vec) : votes i l ≤ 4096 * l.length := by
  induction l with
  | nil => simp [votes]
  | cons v l ih =>
    have hs (x : ℤ) : scale x ≤ 16 := by unfold scale; split_ifs <;> decide
    have hm : mass v ≤ 4096 :=
      Nat.mul_le_mul (Nat.mul_le_mul (hs v.1) (hs v.2.1)) (hs v.2.2)
    have he : amount i v ≤ 4096 := by unfold amount; split <;> omega
    change amount i v + votes i l ≤ _
    rw [List.length_cons,Nat.mul_succ]
    omega

end Spencer.Exact14.Angle
