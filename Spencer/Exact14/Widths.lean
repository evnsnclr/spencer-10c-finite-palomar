module

public import Spencer.Exact14.Split

@[expose] public section

/-!
# Enumerating cell widths

Fix the cells with at least two weak coefficients. The three known
totals of weak coordinates then determine the singleton cells, and
the remaining coordinates form the cell with no weak coefficient.
-/

namespace Spencer.Exact14.Angle

abbrev Widths := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def choices (x y z : ℕ) : List Widths :=
  (List.range (min (min x y) z + 1)).flatMap fun h =>
  (List.range (min x y - h + 1)).flatMap fun d =>
  (List.range (min (x - h - d) (z - h) + 1)).flatMap fun f =>
  (List.range (min (y - h - d) (z - h - f) + 1)).flatMap fun g =>
  let b := x - d - f - h
  let c := y - d - g - h
  let e := z - f - g - h
  let m := b+c+d+e+f+g+h
  if m ≤ 14 then [(14-m,b,c,d,e,f,g,h)] else []

theorem mem_choices {a b c : Kind} {i j k l m n p q : ℕ}
    (h : Shape a b c i j k l m n p q) :
    (i,j,k,l,m,n,p,q) ∈ choices a.weak b.weak c.weak := by
  unfold Shape at h
  simp only [choices,List.mem_flatMap,List.mem_range]
  refine ⟨q, by omega, l, by omega, n, by omega, p, by omega, ?_⟩
  have hj : a.weak - l - n - q = j := by omega
  have hk : b.weak - l - p - q = k := by omega
  have hm : c.weak - n - p - q = m := by omega
  rw [hj,hk,hm]
  split
  · simp only [List.mem_singleton,Prod.mk.injEq]
    exact ⟨by omega,trivial⟩
  · omega

def Valid (a b c : Kind) (w : Widths) :=
  let (i,j,k,l,m,n,p,q) := w
  run a b c (body a b c i j k l m n p q) = true

lemma cons_valid {a b c : Kind} {w : Widths} {l : List Widths}
    (h : Valid a b c w) (ht : ∀ i ∈ l, Valid a b c i) :
    ∀ i ∈ w::l, Valid a b c i := List.forall_mem_cons.mpr ⟨h,ht⟩

lemma case_of_list {a b c : Kind} (l : List Widths)
    (e : choices a.weak b.weak c.weak = l)
    (h : ∀ w ∈ l, Valid a b c w) : Case a b c := by
  apply enough
  intro i j k l' m n p q hh
  have hm := mem_choices hh
  rw [e] at hm
  exact h (i,j,k,l',m,n,p,q) hm

end Spencer.Exact14.Angle
