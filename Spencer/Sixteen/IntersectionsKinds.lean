module

public import Spencer.Sixteen.IntersectionsLaw

@[expose] public section

/-! # Four column types and the three Hamming distances -/
namespace Spencer16.Profile
open Finset
open Spencer14.Profile (Vec Test law law_perm)

inductive Kind where
  | aaa | aab | aba | abb
  deriving DecidableEq
open Kind

def vec : Kind → Vec
  | aaa => (1,1,1)
  | aab => (1,1,-1)
  | aba => (1,-1,1)
  | abb => (1,-1,-1)

def classify (x y z : Bool) : Kind :=
  if x = y then if x = z then aaa else aab
  else if x = z then aba else abb

noncomputable def profile (r s t : Ω) : List Kind :=
  (univ : Finset (Fin 16)).toList.map fun j => classify (r j) (s j) (t j)

lemma profile_length (r s t : Ω) : (profile r s t).length = 16 := by simp [profile]

lemma profile_law (r s t : Ω) (f : Test) :
    total (column r s t) univ f = law ((profile r s t).map vec) f 0 := by
  rw [profile,List.map_map]
  apply total_eq_law
  intro j
  simp only [column,signOf,Function.comp_def]
  cases r j <;> cases s j <;> cases t j <;> decide

def core (a b c d : ℕ) : List Kind :=
  List.replicate a aaa ++ List.replicate b aab ++
  List.replicate c aba ++ List.replicate d abb

def sorted (l : List Kind) : List Kind :=
  core (l.count aaa) (l.count aab) (l.count aba) (l.count abb)

lemma profile_sorted (l : List Kind) : l.Perm (sorted l) := by
  apply List.perm_iff_count.mpr
  intro i
  cases i <;> simp [sorted,core,List.count_replicate]

def dist (r s : Ω) := ∑ j, if r j = s j then 0 else 1

def mass (w : Kind → ℕ) (l : List Kind) := (l.map w).sum

lemma mass_sorted (l : List Kind) (w : Kind → ℕ) :
    mass w l = l.count aaa * w aaa + l.count aab * w aab +
      l.count aba * w aba + l.count abb * w abb := by
  rw [mass,((profile_sorted l).map w).sum_eq]
  simp [sorted,core,add_assoc]

lemma dist_profile (r s t : Ω) :
    let l := profile r s t
    dist r s = l.count aba + l.count abb ∧
    dist r t = l.count aab + l.count abb ∧
    dist s t = l.count aab + l.count aba := by
  let xy : Kind → ℕ := fun i => if i = aba ∨ i = abb then 1 else 0
  let xz : Kind → ℕ := fun i => if i = aab ∨ i = abb then 1 else 0
  let yz : Kind → ℕ := fun i => if i = aab ∨ i = aba then 1 else 0
  let l := profile r s t
  have hxy : dist r s = mass xy l := by
    simp only [dist,mass,l,profile,List.map_map,Function.comp_def,sum_map_toList]
    exact Finset.sum_congr rfl fun j _ => by cases r j <;> cases s j <;> cases t j <;> decide
  have hxz : dist r t = mass xz l := by
    simp only [dist,mass,l,profile,List.map_map,Function.comp_def,sum_map_toList]
    exact Finset.sum_congr rfl fun j _ => by cases r j <;> cases s j <;> cases t j <;> decide
  have hyz : dist s t = mass yz l := by
    simp only [dist,mass,l,profile,List.map_map,Function.comp_def,sum_map_toList]
    exact Finset.sum_congr rfl fun j _ => by cases r j <;> cases s j <;> cases t j <;> decide
  simp [hxy,hxz,hyz,mass_sorted,xy,xz,yz,l]

lemma count_sum (r s t : Ω) :
    let l := profile r s t
    l.count aaa + l.count aab + l.count aba + l.count abb = 16 := by
  have h := (profile_sorted (profile r s t)).length_eq.symm.trans (profile_length r s t)
  simpa only [sorted,core,List.length_append,List.length_replicate] using h

lemma dist_le (r s : Ω) : dist r s ≤ 16 := by
  rw [(dist_profile r s r).1]
  have h := count_sum r s r
  dsimp only at h
  omega

lemma color_dist (r s : Ω) : color r = color s ↔ dist r s % 2 = 0 := by
  let I (r : Ω) := (univ.filter fun i => r i = false).card
  let J := ∑ i, if r i = false ∧ s i = false then 1 else 0
  have h : I r + I s = dist r s + 2 * J := by
    simp only [I,Finset.card_filter,dist,J,Finset.mul_sum,← sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases r i <;> cases s i <;> decide
  change decide (I r % 2 = 0) = decide (I s % 2 = 0) ↔ _
  rw [decide_eq_decide]
  omega

end Spencer16.Profile
