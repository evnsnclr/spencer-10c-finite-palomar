module

public import Spencer.Exact14.Order

@[expose] public section

/-!
# Correctness of the recursion over relative signs

Along a branch, the three truth tables include the signs of the prefix
already read. The remaining columns are positive in the tables. Each
recursive call incorporates the next signed column, updating at most
two of the three tables.
-/

namespace Spencer.Exact14.Angle
open Bits Spencer14.Profile

lemma votes_pair_le (l : List Vec) :
    votes 0 l + votes 1 l ≤ ((l.map unitVec).map mass).sum := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    have he : amount 0 v + amount 1 v ≤ mass v := by
      unfold amount
      split_ifs <;> omega
    change amount 0 v + votes 0 l + (amount 1 v + votes 1 l) ≤ _
    rw [List.map_cons,List.map_cons,List.sum_cons,mass_unit]
    omega

lemma possible_ok {a b c : Kind} {l : List Vec} {u v w t : ℕ}
    (h : admissible a b c (u+votes 0 l) (v+votes 1 l) (w+votes 2 l) (t+votes 3 l) = true) :
    possible a b c ((l.map unitVec).map mass).sum u v w t = true := by
  have h0 := votes_le 0 l
  have h1 := votes_le 1 l
  have h2 := votes_le 2 l
  have h3 := votes_pair_le l
  simp only [List.map_map] at h0 h1 h2 h3
  by_cases hab : a = b
  · by_cases hbc : b = c <;> simp [possible,admissible,hab,hbc,Nat.ble_eq] at h ⊢ <;> omega
  · simp [possible,admissible,hab,Nat.ble_eq] at h ⊢
    omega

def nextLo (j : Vec) (l : List Vec) := if same (unitVec j) (l.map unitVec) then slot j else 0

def flipIf (w : ℤ) (n a : ℕ) := if w < 0 then changeBit 14 n a else a

lemma flipIf_ok {p q : List ℤ} {w : ℤ} {m n : ℕ} (hn : q.length = n) (hl : p.length + (n+1) = 14)
    (h : Realizes (p ++ |w|::q) m) :
    Realizes (p ++ w::q) (flipIf w n m) := by
  subst n
  unfold flipIf
  split
  next hw =>
    have h' := flip_ok accept p q |w| 14 m hl.symm h
    rw [abs_of_neg hw,neg_neg] at h'
    exact h'
  next hw =>
    rw [abs_of_nonneg (not_lt.mp hw)] at h
    exact h

lemma freeB_of_neg {j : Vec} (hp : Positive j) (hn : j.2.1 < 0) :
    freeB (unitVec j) = true := by
  simp [freeB,unitVec]
  unfold Positive at hp
  omega

lemma freeC_of_neg {j : Vec} (hp : Positive j) (hn : j.2.2 < 0) :
    freeC (unitVec j) = true := by
  simp [freeC,unitVec]
  unfold Positive at hp
  omega

lemma walk_step {a b c : Kind} {x y z lo u v w t : ℕ} {j : Vec} {l : List Vec}
    (hp : Positive j) (hl : lo ≤ slot j)
    (hd : possible a b c (((j::l).map unitVec).map mass).sum u v w t = true)
    (h : walk a b c x ((j::l).map unitVec) lo u v w t y z = true) :
    walk a b c x (l.map unitVec) (nextLo j l)
      (u+amount 0 j) (v+amount 1 j) (w+amount 2 j) (t+amount 3 j)
      (flipIf j.2.1 l.length y) (flipIf j.2.2 l.length z) = true := by
  rw [List.map_cons] at hd h
  rw [walk,hd] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.length_map,mass_unit] at h
  simp only [amount,canon_id hp,nextLo,flipIf]
  by_cases hy : j.2.1 < 0
  · have hB := freeB_of_neg hp hy
    by_cases hz : j.2.2 < 0
    · have hC := freeC_of_neg hp hz
      simpa [slot,hy,hz,hB,hC] using h.2
    · have hl' : lo.ble 2 = true := by simpa [slot,hy,hz,Nat.ble_eq] using hl
      simpa [slot,hy,hz,hB,hl'] using h.1.2
  · by_cases hz : j.2.2 < 0
    · have hC := freeC_of_neg hp hz
      have hl' : lo.ble 1 = true := by simpa [slot,hy,hz,Nat.ble_eq] using hl
      simpa [slot,hy,hz,hC,hl'] using h.1.1.2
    · have hl' : lo.ble 0 = true := by simpa [slot,hy,hz,Nat.ble_eq] using hl
      simpa [slot,hy,hz,hl'] using h.1.1.1

def bySlot (j k : Vec) := unitVec j = unitVec k → slot j ≤ slot k

def lower (lo : ℕ) (l : List Vec) := ∀ j, l.head? = some j → lo ≤ slot j

lemma lower_tail {j : Vec} {l : List Vec} (hs : ∀ k ∈ l, bySlot j k) :
    lower (nextLo j l) l := by
  intro k hk
  unfold nextLo
  split
  next he =>
    simp only [same,List.head?_map,hk,Option.map_some,beq_iff_eq,Option.some.injEq] at he
    exact hs k (List.mem_of_mem_head? hk) he.symm
  next => exact Nat.zero_le _

set_option maxRecDepth 4096 in
lemma walk_ok (a b c : Kind) (x y z lo u v w t : ℕ) (p l : List Vec)
    (hl : (p++l).length = 14)
    (hp : ∀ j ∈ l, Positive j) (hs : l.Pairwise bySlot) (hn : lower lo l)
    (hx : Realizes ((p ++ l.map unitVec).map Prod.fst) x)
    (hy : Realizes ((p ++ l.map unitVec).map fun v => v.2.1) y)
    (hz : Realizes ((p ++ l.map unitVec).map fun v => v.2.2) z)
    (hd : admissible a b c (u+votes 0 l) (v+votes 1 l) (w+votes 2 l) (t+votes 3 l) = true)
    (h : walk a b c x (l.map unitVec) lo u v w t y z = true) : Good a b c (p++l) := by
  induction l generalizing p lo y z u v w t with
  | nil =>
    simp only [votes,List.map_nil,List.sum_nil,Nat.add_zero] at hd
    simp only [List.map_nil,List.append_nil] at hx hy hz hl ⊢
    rw [List.map_nil,walk,hd,Bool.not_true,Bool.false_or] at h
    exact good_of_masks hl hx hy hz h
  | cons j l ih =>
    obtain ⟨hs₁,hs₂⟩ := List.pairwise_cons.mp hs
    have hpos := hp j (List.mem_cons_self ..)
    have hnext := walk_step hpos (hn j rfl) (possible_ok hd) h
    have he : p ++ j::l = (p++[j]) ++ l := by simp
    rw [he] at hl ⊢
    refine ih _ _ _ _ _ _ _ (p++[j]) hl (fun k hk => hp k (List.mem_cons_of_mem _ hk))
      hs₂ (lower_tail hs₁) ?_ ?_ ?_ ?_ hnext
    · simpa only [List.map_cons,List.append_assoc,List.singleton_append,List.map_append,
        unitVec,abs_of_nonneg hpos.1] using hx
    · simp only [List.map_cons,List.append_assoc,List.singleton_append,List.map_append] at hy ⊢
      refine flipIf_ok (by simp) ?_ hy
      simp at hl ⊢
      omega
    · simp only [List.map_cons,List.append_assoc,List.singleton_append,List.map_append] at hz ⊢
      refine flipIf_ok (by simp) ?_ hz
      simp at hl ⊢
      omega
    · simpa only [votes,List.map_cons,List.sum_cons, Nat.add_assoc] using hd

lemma run_ok {a b c : Kind} {l : List Vec}
    (hl : l.length = 14) (hp : ∀ j ∈ l, Positive j) (hs : l.Pairwise bySlot)
    (hd : Ordered l a b c) (hr : run a b c (l.map unitVec) = true) :
    Good a b c l := by
  have mask (f : Vec → ℤ) : Realizes ((l.map unitVec).map f) (base (l.map unitVec) f) := by
    have h := tab_ok accept ((l.map unitVec).map f) 0
    rw [List.length_map,List.length_map,hl] at h
    simpa only [zero_add,Realizes,base] using h
  refine walk_ok _ _ _ _ _ _ 0 0 0 0 0 [] l hl hp hs
    (fun _ _ => Nat.zero_le _) (mask _) (mask _) (mask _) ?_ hr
  simpa only [Nat.zero_add,Ordered] using hd

end Spencer.Exact14.Angle
