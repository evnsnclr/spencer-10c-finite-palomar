module

public import Spencer.Exact14.Moments

@[expose] public section

/-!
# The finite budget for fourteen templates

We compute the ordered triple total from the counts of the four kinds,
correcting for repeated row indices. The final test has 680 cases.
-/
set_option autoImplicit false
noncomputable section
namespace Spencer.Exact14.Budget
open Finset Moments

structure Counts where
  c : ℕ
  t : ℕ
  l : ℕ
  r : ℕ

namespace Counts

def fold (n : Counts) (f : Kind → ℕ) :=
  n.c * f .C + n.t * f .T + n.l * f .L + n.r * f .R

def mass (n : Counts) := n.fold (fun i => i.size + i.extra)
def single (n : Counts) := n.fold (fun i => gain i i i)
def double (n : Counts) := n.fold (fun i => n.fold (fun j => gain i i j))
def cube (n : Counts) :=
  n.fold (fun i => n.fold (fun j => n.fold (fun k => gain i j k)))

def ok (n : Counts) : Bool :=
  decide (7200000*n.mass + 6*n.double < 7200000*16312 + 2*n.cube + 4*n.single)

def checkAll : Bool :=
  (List.range 15).all fun c => (List.range (15-c)).all fun t =>
    (List.range (15-c-t)).all fun l => ok ⟨c,t,l,14-c-t-l⟩

set_option maxHeartbeats 5000000 in
theorem checked : checkAll = true := by decide +kernel

theorem valid (n : Counts) (h : n.c+n.t+n.l+n.r = 14) :
    7200000*n.mass + 6*n.double < 7200000*16312 + 2*n.cube + 4*n.single := by
  obtain ⟨c,t,l,r⟩ := n
  change c+t+l+r = 14 at h
  have h₁ := List.all_eq_true.mp checked c (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ t (List.mem_range.mpr (by omega))
  have h₃ := List.all_eq_true.mp h₂ l (List.mem_range.mpr (by omega))
  rw [show 14-c-t-l = r by omega] at h₃
  exact of_decide_eq_true h₃

end Counts

variable {I : Type} [DecidableEq I]

def counts (S : Finset I) (κ : I → Kind) : Counts :=
  ⟨(S.filter fun i => κ i = .C).card,(S.filter fun i => κ i = .T).card,
   (S.filter fun i => κ i = .L).card,(S.filter fun i => κ i = .R).card⟩

omit [DecidableEq I] in
theorem counts_sum (S : Finset I) (κ : I → Kind) (f : Kind → ℕ) :
    (∑ i ∈ S, f (κ i)) = (counts S κ).fold f := by
  have he (i : I) :
      f (κ i) = (if κ i = .C then f .C else 0) + (if κ i = .T then f .T else 0) +
        (if κ i = .L then f .L else 0) + (if κ i = .R then f .R else 0) := by
    cases κ i <;> simp
  simp only [he,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,counts,Counts.fold]

omit [DecidableEq I] in
theorem counts_sum_real (S : Finset I) (κ : I → Kind) (f : Kind → ℕ) :
    (∑ i ∈ S, (f (κ i):ℝ)) = ((counts S κ).fold f:ℝ) := by
  exact_mod_cast counts_sum S κ f

theorem triples_eq_pairs (S : Finset I) (f : I → I → I → ℝ) :
    triples S f = pairs S (fun i j => (∑ k ∈ S, f i j k) - f i j i - f i j j) := by
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  by_cases hij : i = j
  · simp [hij]
  have he (k : I) : (if i ≠ j ∧ i ≠ k ∧ j ≠ k then f i j k else 0) =
      f i j k - (if i=k then f i j k else 0) - (if j=k then f i j k else 0) := by
    by_cases e : i=k
    · subst k; simp [hij,Ne.symm hij]
    by_cases e' : j=k <;> simp [hij,e,e']
  simp only [he,sum_sub_distrib,sum_ite_eq,if_pos hi,if_pos hj,if_pos hij]

theorem pairs_eq (S : Finset I) (f : I → I → ℝ) :
    pairs S f = (∑ i ∈ S, ∑ j ∈ S, f i j) - ∑ i ∈ S, f i i := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have he (j : I) : (if i ≠ j then f i j else 0) = f i j - if i=j then f i j else 0 := by
    by_cases e : i=j <;> simp [e]
  simp only [he,sum_sub_distrib,sum_ite_eq,if_pos hi]

theorem triples_eq_cube (S : Finset I) (f : I → I → I → ℝ)
    (h : ∀ i j, f i j i = f i i j) (h' : ∀ i j, f i j j = f j j i) :
    triples S f = (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, f i j k) -
      3*(∑ i ∈ S, ∑ j ∈ S, f i i j) + 2*(∑ i ∈ S, f i i i) := by
  rw [triples_eq_pairs,pairs_eq]
  have he : (∑ i ∈ S, ∑ j ∈ S, f i j i) = ∑ i ∈ S, ∑ j ∈ S, f i i j :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
  have he' : (∑ i ∈ S, ∑ j ∈ S, f i j j) = ∑ i ∈ S, ∑ j ∈ S, f i i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h' j i
  simp only [sum_sub_distrib,he,he']
  ring

theorem triples_counts (S : Finset I) (κ : I → Kind) :
    triples S (fun i j k => (gain (κ i) (κ j) (κ k) : ℝ)) =
      (counts S κ).cube - 3*((counts S κ).double:ℝ) + 2*((counts S κ).single:ℝ) := by
  rw [triples_eq_cube]
  · unfold Counts.cube Counts.double Counts.single
    simp only [← counts_sum_real]
  · intro i j; rw [gain_swap']
  · intro i j; rw [gain_swap,gain_swap' (κ j)]

theorem cost_lt (S : Finset I) (hS : S.card = 14) (κ : I → Kind) :
    7200000 * (∑ i ∈ S, (((κ i).size:ℝ) + (κ i).extra)) <
      7200000 * 16312 + 2 * triples S (fun i j k => (gain (κ i) (κ j) (κ k) : ℝ)) := by
  let n := counts S κ
  have hn : n.c + n.t + n.l + n.r = 14 := by
    have h := counts_sum S κ (fun _ => 1)
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,hS,Counts.fold,n] using h.symm
  have h := Counts.valid n hn
  have hr : 7200000*(n.mass:ℝ) + 6*n.double <
      7200000*16312 + 2*(n.cube:ℝ) + 4*n.single := by exact_mod_cast h
  have hm : (∑ i ∈ S, (((κ i).size:ℝ) + (κ i).extra)) = n.mass := by
    simpa only [Nat.cast_add,n,Counts.mass] using counts_sum_real S κ (fun a => a.size + a.extra)
  rw [hm,triples_counts]
  dsimp [n] at hr ⊢
  linarith

variable {X : Type} [DecidableEq X] [Fintype X]

omit [DecidableEq I] [Fintype X] in
theorem enlarge (F B : I → Finset X) (S : Finset I) :
    (S.biUnion B).card ≤ (S.biUnion F).card + ∑ i ∈ S, (B i \ F i).card := by
  have hsub : S.biUnion B ⊆ (S.biUnion F) ∪ S.biUnion (fun i => B i \ F i) := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
    by_cases hf : x ∈ F i
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,hf⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨hxi,hf⟩⟩)
  exact (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

theorem excluded (F B : I → Finset X) (S : Finset I) (hS : S.card = 14)
    (κ : I → Kind) (w : Kind → Kind → ℕ → ℕ)
    (hw : ∀ a b p, w a b p ≤ 100000)
    (hh : ∀ i j k, TripleBound w (κ i) (κ j) (κ k)
      (pairCard F i j) (pairCard F i k) (pairCard F j k) (tripleCard F i j k))
    (hf : ∀ i, (F i).card ≤ (κ i).size) (hb : ∀ i, (B i \ F i).card ≤ (κ i).extra) :
    (S.biUnion B).card < 16312 := by
  have he : ((S.biUnion B).card:ℝ) ≤ (S.biUnion F).card +
      ∑ i ∈ S, ((B i \ F i).card:ℝ) := by exact_mod_cast enlarge F B S
  have hc := cost_lt S hS κ
  have hm := weighted F S hS κ w hw hh
  have hs : (∑ i ∈ S, ((F i).card:ℝ)) + (∑ i ∈ S, ((B i \ F i).card:ℝ)) ≤
      ∑ i ∈ S, (((κ i).size:ℝ) + (κ i).extra) := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    exact_mod_cast Nat.add_le_add (hf i) (hb i)
  have h : ((S.biUnion B).card:ℝ) < 16312 := by linarith only [he,hc,hm,hs]
  exact_mod_cast h

end Spencer.Exact14.Budget
