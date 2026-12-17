module

public import Spencer.Exact14.Gains
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# A weighted cubic union bound

Ordered distinct tuples avoid any need to choose an order on the row indices.
We distribute the available savings across all fourteen rows, independently
at each point of the sign cube.
-/
noncomputable section
namespace Spencer.Exact14.Moments
open Finset

variable {I X : Type} [DecidableEq I] [DecidableEq X] [Fintype X]

def pairs (S : Finset I) (p : I → I → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then p i j else 0

def triples (S : Finset I) (t : I → I → I → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then t i j k else 0

theorem pairs_const (S : Finset I) (a : ℝ) :
    pairs S (fun _ _ => a) = S.card*((S.card:ℝ)-1)*a := by
  unfold pairs
  have he (i : I) (hi : i ∈ S) :
      (∑ j ∈ S, if i ≠ j then a else 0) = ((S.card:ℝ)-1)*a := by
    have hf (j : I) : (if i ≠ j then a else 0) = a - (if i=j then a else 0) := by
      by_cases hij : i=j <;> simp [hij]
    simp only [hf,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hi]
    ring
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_assoc]

theorem pairs_mono (S : Finset I) {p q : I → I → ℝ}
    (h : ∀ i j, p i j ≤ q i j) : pairs S p ≤ pairs S q := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs
  · exact h i j
  · exact le_rfl

theorem triples_add (S : Finset I) (t u : I → I → I → ℝ) :
    triples S (fun i j k => t i j k + u i j k) = triples S t + triples S u := by
  unfold triples
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem triples_mul (S : Finset I) (a : ℝ) (t : I → I → I → ℝ) :
    triples S (fun i j k => a * t i j k) = a * triples S t := by
  unfold triples
  simp only [mul_sum,mul_ite,mul_zero]

theorem triples_le (S : Finset I) {t u : I → I → I → ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, t i j k ≤ u i j k) :
    triples S t ≤ triples S u := by
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
  split_ifs
  · exact h i hi j hj k hk
  · exact le_rfl

theorem triples_swap (S : Finset I) (t : I → I → I → ℝ) :
    triples S (fun i j k => t j i k) = triples S t := by
  unfold triples
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [ne_comm,and_comm]

theorem triples_swap' (S : Finset I) (t : I → I → I → ℝ) :
    triples S (fun i j k => t i k j) = triples S t := by
  unfold triples
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [ne_comm,and_left_comm]

theorem triples_pair (S : Finset I) (p : I → I → ℝ) :
    triples S (fun i j _ => p i j) = ((S.card:ℝ)-2)*pairs S p := by
  unfold triples pairs
  simp only [mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  by_cases hij : i = j
  · simp [hij]
  have he (k : I) : (if i ≠ j ∧ i ≠ k ∧ j ≠ k then p i j else 0) =
      p i j - (if i=k then p i j else 0) - (if j=k then p i j else 0) := by
    by_cases e : i=k
    · subst k; simp [hij,Ne.symm hij]
    by_cases f : j=k <;> simp [hij,e,f]
  simp only [he,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hi,if_pos hj,if_pos hij]
  ring

theorem triples_const (S : Finset I) (a : ℝ) :
    triples S (fun _ _ _ => a) = ((S.card:ℝ)-2)*(S.card*((S.card:ℝ)-1)*a) := by
  rw [triples_pair,pairs_const]

def edges (p : I → I → ℝ) (i j k : I) : ℝ := p i j + p i k + p j k

theorem triples_edges (S : Finset I) (p : I → I → ℝ) :
    triples S (edges p) = 3*((S.card:ℝ)-2)*pairs S p := by
  have h : triples S (fun i _ k => p i k) = ((S.card:ℝ)-2)*pairs S p :=
    (triples_swap' S (fun i j _ => p i j)).trans (triples_pair S p)
  have h' : triples S (fun _ j k => p j k) = ((S.card:ℝ)-2)*pairs S p :=
    (triples_swap S (fun i _ k => p i k)).trans h
  unfold edges
  rw [triples_add,triples_add,triples_pair,h,h']
  ring

/-- At a point in s templates, instantiate each correction inequality at k=s. -/
theorem pointwise (S : Finset I) (p : I → I → ℝ) (t : I → I → I → ℝ)
    (hp : ∀ i j, p i j ≤ 100000) (ht : ∀ i j k, 0 ≤ t i j k)
    (hc : 3 ≤ S.card → ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
      12*S.card*edges p i j k ≤ 7200000 + S.card*((S.card:ℝ)-2)*t i j k) :
    36*pairs S p + 7200000*(if S.Nonempty then 1 else 0) ≤
      7200000*S.card + triples S t := by
  by_cases hs : 3 ≤ S.card
  · have hm := triples_le S (hc hs)
    rw [triples_mul,triples_edges,triples_add,triples_const,triples_mul] at hm
    have hn : S.Nonempty := card_pos.mp (by omega)
    rw [if_pos hn]
    have hpos : 0 < (S.card:ℝ)*((S.card:ℝ)-2) := by
      have h : (3:ℝ) ≤ S.card := by exact_mod_cast hs
      exact mul_pos (by linarith) (by linarith)
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hm]
  · have hp' := pairs_mono S hp
    have ht' := triples_le S (fun i _ j _ k _ => ht i j k)
    rw [triples_const] at ht'
    rw [pairs_const] at hp'
    by_cases he : S.Nonempty
    · rw [if_pos he]
      have h1 := card_pos.mpr he
      rcases show S.card = 1 ∨ S.card = 2 by omega with e|e <;>
        rw [e] at hp' ht' ⊢ <;> norm_num at hp' ht' ⊢ <;> linarith
    · rw [if_neg he]
      have e : S.card = 0 := by by_contra! h; exact he (card_pos.mp (by omega))
      rw [e] at hp' ht' ⊢
      norm_num at hp' ht' ⊢
      linarith

def hits (F : I → Finset X) (S : Finset I) (x : X) := S.filter fun i => x ∈ F i

def pairCard (F : I → Finset X) (i j : I) := (F i ∩ F j).card

def tripleCard (F : I → Finset X) (i j k : I) := (F i ∩ F j ∩ F k).card

theorem sum_member (A : Finset X) (a : ℝ) :
    (∑ x : X, if x ∈ A then a else 0) = a*A.card := by
  rw [← sum_filter]
  simp [mul_comm]

omit [DecidableEq I] in
theorem sum_hits (F : I → Finset X) (S : Finset I) :
    ∑ x : X, ((hits F S x).card:ℝ) = ∑ i ∈ S, ((F i).card:ℝ) := by
  have hc (A : Finset I) : (A.card:ℝ) = ∑ _i ∈ A, (1:ℝ) := by simp
  simp only [hc,hits,sum_filter]
  rw [sum_comm]
  simp

omit [DecidableEq I] in
theorem sum_union (F : I → Finset X) (S : Finset I) :
    (∑ x : X, if (hits F S x).Nonempty then (1:ℝ) else 0) = (S.biUnion F).card := by
  have he (x : X) : (hits F S x).Nonempty ↔ x ∈ S.biUnion F := by
    simp [hits,Finset.Nonempty]
  simp only [he,sum_member,one_mul]

theorem sum_pairs (F : I → Finset X) (S : Finset I) (p : I → I → ℝ) :
    ∑ x : X, pairs (hits F S x) p = pairs S (fun i j => p i j * pairCard F i j) := by
  simp only [pairs,hits,sum_filter,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he (x : X) :
      (if x ∈ F i then if x ∈ F j then if i ≠ j then p i j else 0 else 0 else 0) =
      if x ∈ F i ∩ F j then (if i ≠ j then p i j else 0) else 0 := by
    simp only [mem_inter]
    split_ifs <;> simp_all
  simp only [he,sum_member]
  by_cases h : i = j <;> simp [h,pairCard]

theorem sum_triples (F : I → Finset X) (S : Finset I) (t : I → I → I → ℝ) :
    ∑ x : X, triples (hits F S x) t =
      triples S (fun i j k => t i j k * tripleCard F i j k) := by
  simp only [triples,hits,sum_filter,ite_sum_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  have he (x : X) (a : ℝ) :
      (if x ∈ F i then if x ∈ F j then if x ∈ F k then a else 0 else 0 else 0) =
      if x ∈ F i ∩ F j ∩ F k then a else 0 := by
    simp only [mem_inter]
    split_ifs <;> simp_all
  simp only [he,sum_member,tripleCard,ite_mul,zero_mul]

theorem union_bound {I : Type} [DecidableEq I]
    (F : I → Finset X) (S : Finset I) (hS : S.card = 14)
    (p : I → I → ℝ) (t : I → I → I → ℝ)
    (hp : ∀ i j, p i j ≤ 100000) (ht : ∀ i j k, 0 ≤ t i j k)
    (hc : ∀ s : ℕ, 3 ≤ s → s ≤ 14 → ∀ i j k, 0 < tripleCard F i j k →
      12*s*edges p i j k ≤ 7200000 + s*((s:ℝ)-2)*t i j k) :
    triples S (edges fun i j => p i j * pairCard F i j) + 7200000*(S.biUnion F).card ≤
      7200000*(∑ i ∈ S, ((F i).card:ℝ)) +
        triples S (fun i j k => t i j k*tripleCard F i j k) := by
  have em (x : X) := pointwise (hits F S x) p t hp ht
  have each (x : X) :
      36*pairs (hits F S x) p + 7200000*(if (hits F S x).Nonempty then 1 else 0) ≤
      7200000*(hits F S x).card + triples (hits F S x) t := by
    apply em
    intro h i hi j hj k hk
    have hm : (hits F S x).card ≤ 14 := (card_filter_le _ _).trans hS.le
    apply hc _ h hm
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_inter.mpr
      ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩,(mem_filter.mp hk).2⟩⟩
  have h := sum_le_sum (s := univ) (fun x _ => each x)
  simp only [sum_add_distrib,← mul_sum,sum_pairs,sum_union,sum_hits,sum_triples] at h
  rw [triples_edges,hS]
  norm_num
  exact h

/-- Spend the excess pair credit uniformly over a triple's intersection.
When the intersection is empty, no correction is needed. -/
def correction (P g t : ℕ) : ℝ := ((P:ℝ)-2*g)/t

theorem correction_bound (S P g t : ℕ)
    (hc : ∀ s : ℕ, 3 ≤ s → s ≤ 14 →
      s*(s-2)*(2*g) + 12*(s*S-600000)*t ≤ s*(s-2)*P) :
    0 ≤ correction P g t ∧
    2*(g:ℝ)+correction P g t*t ≤ P ∧
    ∀ s : ℕ, 3 ≤ s → s ≤ 14 → 0 < t →
      12*s*(S:ℝ) ≤ 7200000 + s*((s:ℝ)-2)*correction P g t := by
  have h0 := hc 3 le_rfl (by decide)
  have h1 : 2*g ≤ P := by norm_num at h0; omega
  have h2 : 2*(g:ℝ) ≤ P := by exact_mod_cast h1
  have hn : 0 ≤ correction P g t := div_nonneg (sub_nonneg.mpr h2) (Nat.cast_nonneg _)
  refine ⟨hn,?_,?_⟩
  · by_cases ht : t = 0
    · simpa [ht] using h2
    have he : (t:ℝ) ≠ 0 := by exact_mod_cast ht
    rw [correction,div_mul_cancel₀ _ he]
    linarith
  · intro s hs hs' ht
    have h := hc s hs hs'
    have ha : 12*s*S*t ≤ 12*(s*S-600000)*t + 7200000*t := by
      rw [← add_mul]
      apply Nat.mul_le_mul_right
      rw [mul_assoc]
      omega
    have he : s*(s-2)*(2*g) + 12*s*S*t ≤ s*(s-2)*P + 7200000*t := by omega
    have hr : (s:ℝ)*(s-2)*(2*g) + 12*s*S*t ≤ s*((s:ℝ)-2)*P + 7200000*t := by
      rw [show (s:ℝ)-2 = ((s-2:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 2 ≤ s)]; norm_num]
      exact_mod_cast he
    have ht' : (0:ℝ) < t := by exact_mod_cast ht
    apply le_of_mul_le_mul_right _ ht'
    rw [add_mul,mul_assoc ((s:ℝ)*(s-2)),correction,div_mul_cancel₀ _ ht'.ne']
    linarith only [hr]

/-- Generic credit estimate for a family of fourteen template sets. -/
theorem weighted (F : I → Finset X) (S : Finset I) (hS : S.card = 14)
    (κ : I → Kind) (w : Kind → Kind → ℕ → ℕ)
    (hw : ∀ a b p, w a b p ≤ 100000)
    (hh : ∀ i j k, TripleBound w (κ i) (κ j) (κ k)
      (pairCard F i j) (pairCard F i k) (pairCard F j k) (tripleCard F i j k)) :
    2 * triples S (fun i j k => (gain (κ i) (κ j) (κ k) : ℝ)) +
      7200000*(S.biUnion F).card ≤ 7200000*(∑ i ∈ S, ((F i).card:ℝ)) := by
  let W (i j : I) := w (κ i) (κ j) (pairCard F i j)
  let B (i j : I) := W i j * pairCard F i j
  let C (i j k : I) := correction (B i j + B i k + B j k)
    (gain (κ i) (κ j) (κ k)) (tripleCard F i j k)
  let p (i j : I) : ℝ := W i j
  let q (i j : I) := p i j * pairCard F i j
  let G (i j k : I) : ℝ := gain (κ i) (κ j) (κ k)
  have h (i j k : I) :
      0 ≤ C i j k ∧ 2*G i j k + C i j k * tripleCard F i j k ≤ edges q i j k ∧
      ∀ s : ℕ, 3 ≤ s → s ≤ 14 → 0 < tripleCard F i j k →
        12*s*edges p i j k ≤ 7200000 + s*((s:ℝ)-2)*C i j k := by
    have he := correction_bound (W i j + W i k + W j k) (B i j + B i k + B j k)
      (gain (κ i) (κ j) (κ k)) (tripleCard F i j k) (hh i j k)
    simpa only [B,C,G,edges,p,q,Nat.cast_add,Nat.cast_mul] using he
  have hp (i j : I) : p i j ≤ 100000 := by
    have hw' : W i j ≤ 100000 := hw _ _ _
    unfold p
    exact_mod_cast hw'
  have h₁ := union_bound F S hS p C hp (fun i j k => (h i j k).1)
    (fun s hs hs' i j k => (h i j k).2.2 s hs hs')
  have h₂ := triples_le S (fun i _ j _ k _ => (h i j k).2.1)
  rw [triples_add,triples_mul] at h₂
  change triples S (edges q) + _ ≤ _ at h₁
  change 2*triples S G + _ ≤ _
  linarith only [h₁,h₂]

end Spencer.Exact14.Moments
