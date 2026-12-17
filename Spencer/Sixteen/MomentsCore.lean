module

public import Spencer.Exact14.Budget
public import Spencer.Sixteen.Bounds
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Cubic bounds for a two-colored family of sets

We use full sign counts and ordered distinct tuples. The parity-sensitive
triple baseline is an affine function of the three pair baselines, so
a single lower bound for the pair baseline sum suffices.
-/
set_option autoImplicit false
noncomputable section
namespace Spencer16.Moments
open Finset Spencer.Exact14.Moments

variable {I X : Type} [DecidableEq I] [DecidableEq X] [Fintype X]

theorem cubic_point (s k : ℕ) :
    (k:ℝ)*(k+1)*(if 0 < s then 1 else 0) + (2*(k:ℝ)-1)*(s*((s:ℝ)-1)) ≤
      (k:ℝ)*(k+1)*s + ((s:ℝ)-2)*(s*((s:ℝ)-1)) := by
  by_cases hs : 0 < s
  · rw [if_pos hs]
    have hh : 0 ≤ ((s:ℝ)-k)*((s:ℝ)-k-1) := by
      by_cases h : k < s
      · have h' : (k:ℝ)+1 ≤ s := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
      · have h' : (s:ℝ) ≤ k := by exact_mod_cast le_of_not_gt h
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h1 : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith only [mul_nonneg (sub_nonneg.mpr h1) hh]
  · have : s = 0 := by omega
    simp [this]

theorem cubic (B : I → Finset X) (S : Finset I) (k : ℕ)
    (hb : ∀ i ∈ S, (B i).card = 5034) :
    (k:ℝ)*(k+1)*(S.biUnion B).card + (2*(k:ℝ)-1)*pairs S (fun i j => pairCard B i j) ≤
      (k:ℝ)*(k+1)*(5034*S.card) + triples S (fun i j l => tripleCard B i j l) := by
  have each (x : X) :
      (k:ℝ)*(k+1)*(if (hits B S x).Nonempty then 1 else 0) +
        (2*(k:ℝ)-1)*pairs (hits B S x) (fun _ _ => 1) ≤
      (k:ℝ)*(k+1)*(hits B S x).card + triples (hits B S x) (fun _ _ _ => 1) := by
    simp only [pairs_const,triples_const,mul_one,← card_pos]
    exact cubic_point _ k
  have h := sum_le_sum (s := univ) (fun x _ => each x)
  have hm : (∑ i ∈ S, ((B i).card:ℝ)) = 5034*S.card := by
    rw [sum_congr rfl (g := fun _ => (5034:ℝ)) (by
      intro i hi
      rw [hb i hi]
      norm_num)]
    simp [mul_comm]
  simp only [sum_add_distrib,← mul_sum,Spencer.Exact14.Moments.sum_union,sum_pairs,sum_hits,sum_triples,one_mul,hm] at h
  exact h

theorem parity_affine (a b c : Bool) :
    140*t₀ a b c + 1400 = 3*(p₀ a b + p₀ a c + p₀ b c) := by
  cases a <;> cases b <;> cases c <;> decide

def base (f : I → Bool) (i j : I) : ℝ := p₀ (f i) (f j)

def lower (m : ℕ) : ℝ := 280*m*((m:ℝ)-1) - 280*((m*m/4:ℕ):ℝ)

theorem pairs_base (S : Finset I) (f : I → Bool) : lower S.card ≤ pairs S (base f) := by
  let a := (S.filter fun i => f i = true).card
  let b := (S.filter fun i => ¬ f i = true).card
  have hm : a+b = S.card := card_filter_add_card_filter_not (s := S) _
  have hprod : a*b ≤ S.card*S.card/4 := by
    rw [← hm,Nat.le_div_iff_mul_le (by decide : 0 < 4)]
    have h : (a:ℤ)*b*4 ≤ (a+b:ℤ)*(a+b) := by nlinarith [sq_nonneg ((a:ℤ)-b)]
    exact_mod_cast h
  have hsum (g : Bool → ℝ) :
      (∑ i ∈ S, g (f i)) = (a:ℝ) * g true + b * g false := by
    have hh (i : I) :
        g (f i) = (if f i = true then g true else 0) +
          (if ¬ f i = true then g false else 0) := by cases f i <;> simp
    simp only [hh,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,a,b]
  have ht : (∑ i ∈ S, ∑ j ∈ S, base f i j) =
      (a:ℝ)*(a*280+b*140) + b*(a*140+b*280) := by
    have each (i : I) := hsum (fun y => (p₀ (f i) y:ℝ))
    unfold base
    simp only [each]
    simpa [p₀] using hsum (fun x => (a:ℝ)*p₀ x true + b*p₀ x false)
  have diag : (∑ i ∈ S, base f i i) = S.card*(280:ℝ) := by simp [base,p₀]
  have hr : (a:ℝ)+b = S.card := by exact_mod_cast hm
  have ha : (a:ℝ)*b ≤ ((S.card*S.card/4:ℕ):ℝ) := by exact_mod_cast hprod
  rw [Spencer.Exact14.Budget.pairs_eq,ht,diag,lower]
  rw [← hr]
  linarith only [ha]

omit [Fintype X] in
theorem triples_bound (B : I → Finset X) (S : Finset I) (f : I → Bool)
    (ht : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S, i ≠ j → i ≠ l → j ≠ l →
      33*tripleCard B i j l + 4*(p₀ (f i) (f j)+p₀ (f i) (f l)+p₀ (f j) (f l)) ≤
      33*t₀ (f i) (f j) (f l) + 4*(pairCard B i j+pairCard B i l+pairCard B j l)) :
    4620 * triples S (fun i j l => tripleCard B i j l) +
      1383*((S.card:ℝ)-2)*pairs S (base f) +
      46200*S.card*((S.card:ℝ)-1)*((S.card:ℝ)-2) ≤
      1680*((S.card:ℝ)-2)*pairs S (fun i j => pairCard B i j) := by
  let P (i j : I) : ℝ := pairCard B i j
  let T (i j l : I) : ℝ := tripleCard B i j l
  have h :
      triples S (fun i j l => 4620*T i j l + 461*edges (base f) i j l + 46200) ≤
      triples S (fun i j l => 560*edges P i j l) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun l hl => ?_
    split_ifs with he
    · have h₁ := ht i hi j hj l hl he.1 he.2.1 he.2.2
      have h₂ := parity_affine (f i) (f j) (f l)
      dsimp only [T,edges,P,base]
      exact_mod_cast (show 4620*tripleCard B i j l +
        461*(p₀ (f i) (f j)+p₀ (f i) (f l)+p₀ (f j) (f l)) + 46200 ≤
        560*(pairCard B i j+pairCard B i l+pairCard B j l) by omega)
    · exact le_rfl
  rw [triples_add,triples_add,triples_mul,triples_mul,triples_mul,
    triples_edges,triples_edges,triples_const] at h
  unfold P T at h
  linarith only [h]

set_option maxHeartbeats 1500000 in
theorem numeric (m : ℕ) (hlo : 3 ≤ m) (hhi : m ≤ 16) (U Q T R : ℝ)
    (hr : lower m ≤ R)
    (hp : R ≤ Q)
    (ht : 4620*T + 1383*((m:ℝ)-2)*R + 46200*m*((m:ℝ)-1)*((m:ℝ)-2) ≤
      1680*((m:ℝ)-2)*Q)
    (h₂ : 6*U+3*Q ≤ 30204*m+T)
    (h₃ : 12*U+5*Q ≤ 60408*m+T)
    (h₄ : 20*U+7*Q ≤ 100680*m+T) :
    U+26*m+3770*(16-(m:ℝ))+286 ≤ 65536 := by
  interval_cases m <;> norm_num [lower] at * <;> linarith

end Spencer16.Moments
