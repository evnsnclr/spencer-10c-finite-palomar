module

public import Spencer.Exact14.Fast
public import Spencer.Exact14.BitCount
public import Spencer.Fourteen.IntersectionsLaw

@[expose] public section

/-!
# Column lists for three threshold events

Changing any column signs or permuting the columns preserves all the
intersection sizes. Truth tables provide a fast count for a concrete
list. The distribution law is the interface between the two views.
-/
namespace Spencer.Exact14.Angle

open Finset Bits Spencer14.Profile Suffix

def accept (x : ℤ) := decide (12 < |x|)

def project (l : List Vec) (x : List ℤ) : Vec :=
  (Bits.dot (l.map Prod.fst) x,
   Bits.dot (l.map fun v => v.2.1) x, Bits.dot (l.map fun v => v.2.2) x)

def freq (l : List Vec) (f : Vec → Bool) :=
  law l (fun v => if f v then 1 else 0) 0

def xy (v : Vec) := accept v.1 && accept v.2.1
def xz (v : Vec) := accept v.1 && accept v.2.2
def yz (v : Vec) := accept v.2.1 && accept v.2.2
def xyz (v : Vec) := xy v && accept v.2.2

def Good (a b c : Kind) (l : List Vec) : Prop :=
  TripleBound weight a b c (freq l xy) (freq l xz) (freq l yz) (freq l xyz)

def Realizes (v : List ℤ) (m : ℕ) := Holds 14 (fun x => accept (Bits.dot v x)) m

lemma freq_aux (l : List Vec) (f : Vec → Bool) (u : Vec) :
    law l (fun v => if f v then 1 else 0) u =
      Suffix.count (fun x => f (project l x + u)) l.length [] := by
  induction l generalizing u with
  | nil =>
    have he : (0,0,0) = (0 : Vec) := rfl
    simp [law,Suffix.count,project,Bits.dot,he]
  | cons v l ih =>
    rw [List.length_cons, count_split]
    change law l _ (v+u) + law l _ (-v+u) = _
    rw [ih,ih]
    have hp (x : List ℤ) : project (v::l) (1::x) = v + project l x := by
      simp [project,Bits.dot]
      rfl
    have hn (x : List ℤ) : project (v::l) (-1::x) = -v + project l x := by
      simp [project,Bits.dot]
      rfl
    simp only [hp,hn,add_assoc,add_left_comm,add_comm]

lemma freq_eq_count (l : List Vec) (f : Vec → Bool) (hl : l.length = 14) :
    freq l f = Suffix.count (fun x => f (project l x)) 14 [] := by
  rw [freq, freq_aux, hl]
  simp only [add_zero]

lemma good_of_masks {a b c : Kind} {l : List Vec} (hl : l.length = 14)
    {x y z : ℕ}
    (hx : Realizes (l.map Prod.fst) x)
    (hy : Realizes (l.map fun v => v.2.1) y)
    (hz : Realizes (l.map fun v => v.2.2) z)
    (hm : masks a b c x y z = true) :
    Good a b c l := by
  have hp : Holds 14 (fun i => xy (project l i)) (x &&& y) := by
    intro i hi
    rw [Nat.testBit_and,hx _ hi,hy _ hi]
    rfl
  have hq : Holds 14 (fun i => xz (project l i)) (x &&& z) := by
    intro i hi
    rw [Nat.testBit_and,hx _ hi,hz _ hi]
    rfl
  have hr : Holds 14 (fun i => yz (project l i)) (y &&& z) := by
    intro i hi
    rw [Nat.testBit_and,hy _ hi,hz _ hi]
    rfl
  have ht : Holds 14 (fun i => xyz (project l i)) ((x &&& y) &&& z) := by
    intro i hi
    rw [Nat.testBit_and,hp _ hi,hz _ hi]
    rfl
  unfold Good
  simp only [freq_eq_count l _ hl, ← hp.pop_eq, ← hq.pop_eq, ← hr.pop_eq, ← ht.pop_eq]
  exact check_ok hm

lemma good_perm {l r : List Vec} (a b c : Kind) (h : l.Perm r) :
    Good a b c l ↔ Good a b c r := by
  simp only [Good,freq,law_perm h]

lemma good_map (l : List Vec) (a b c : Kind) (f : Vec → Vec)
    (hf : ∀ v, f v = v ∨ f v = -v) :
    Good a b c (l.map f) ↔ Good a b c l := by
  have eq (t : Test) : law (l.map f) t = law l t := by
    induction l with
    | nil => rfl
    | cons v l ih =>
      change step (f v) (law (l.map f) t) = step v (law l t)
      rw [ih]
      rcases hf v with he|he
      · rw [he]
      · rw [he,step_neg]
  simp only [Good,freq,eq]

noncomputable def matrix (A B C : Template) := (univ : Finset (Fin 14)).toList.map
  (column A.row B.row C.row)

lemma matrix_length (A B C : Template) : (matrix A B C).length = 14 := by
  simp [matrix]

lemma freq_matrix (A B C : Template) (f : Vec → Bool) :
    freq (matrix A B C) f = ∑ b : Cube,
      if f (∑ i, A.row i * word b i, ∑ i, B.row i * word b i, ∑ i, C.row i * word b i)
      then 1 else 0 := by
  let u := column A.row B.row C.row
  change law ((univ : Finset (Fin 14)).toList.map u) _ 0 = _
  rw [← total_eq_law u u (fun _ => Or.inl rfl)]
  unfold total u
  simp only [partialSum_column]
  rfl

lemma matrix_ok (A B C : Template) (h : Good A.kind B.kind C.kind (matrix A B C)) :
    TripleBound weight A.kind B.kind C.kind
      (A.set ∩ B.set).card (A.set ∩ C.set).card (B.set ∩ C.set).card
      (A.set ∩ B.set ∩ C.set).card := by
  simp only [Good,freq_matrix,xy,xz,yz,xyz,accept,Bool.and_eq_true,decide_eq_true_eq] at h
  have cnt (E : Finset Cube) : E.card = ∑ b : Cube, if b ∈ E then 1 else 0 := by simp
  rw [cnt (A.set ∩ B.set), cnt (A.set ∩ C.set), cnt (B.set ∩ C.set),
    cnt (A.set ∩ B.set ∩ C.set)]
  simp only [mem_inter, Template.set, mem_event]
  exact h

end Spencer.Exact14.Angle
