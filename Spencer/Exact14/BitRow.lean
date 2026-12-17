module

public import Spencer.Exact14.BitCount
public import Spencer.Exact14.Decision

@[expose] public section

/-!
# Simultaneous testing of all signings in the row decision tree
-/
namespace Spencer.Exact14
open Suffix Bits

namespace Bits

def hi (h : ℤ) : List ℤ → ℕ
  | [] => 0
  | a :: z =>
    let rest := hi h z
    join z.length rest rest |||
      tab (fun v => decide (0 < v)) (List.replicate (z.length+1) 1) ((a+z.sum)-h)

lemma dot_one {x : List ℤ} {n : ℕ} (hx : x.length = n) :
    dot (List.replicate n 1) x = x.sum := by
  subst n
  induction x with
  | nil => rfl
  | cons a x ih => simp only [dot, List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      List.sum_cons,one_mul] at *; rw [ih]

lemma sum_plus {x y : List ℤ} (h : x.length = y.length) :
    (plus x y).sum = x.sum + y.sum := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [plus]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      have he := ih (y := y) (Nat.succ.inj h)
      simp only [plus,List.zipWith_cons_cons,List.sum_cons] at *
      omega

lemma hi_ok (h : ℤ) (z : List ℤ) :
    Holds z.length (fun x => high h (plus x z)) (hi h z) := by
  induction z with
  | nil =>
    intro i hi
    simp [read,high,plus,Bits.hi]
  | cons a z ih =>
    have hu : Holds (z.length+1) (fun x => high h (plus x.tail z))
        (join z.length (hi h z) (hi h z)) := join_ok ih ih
    have hv := tab_ok (fun v => decide (0 < v))
      (List.replicate (z.length+1) 1) ((a+z.sum)-h)
    rw [List.length_replicate] at hv
    intro i hi'
    rw [hi,Nat.testBit_or,hu i hi',hv i hi']
    dsimp only
    rw [dot_one (read_len _ _)]
    have hs := sum_plus (x := read z.length i) (y := z) (read_len _ _)
    simp only [List.length_cons, read,List.tail_cons,plus,List.zipWith_cons_cons,high,List.sum_cons] at *
    rw [Bool.or_comm]
    congr 1
    apply decide_eq_decide.mpr
    omega

lemma hi_zero (n : ℕ) : Holds n (high 6) (hi 6 (List.replicate n 0)) := by
  have hp (x : List ℤ) : plus x (List.replicate x.length 0) = x := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      simp only [plus,List.length_cons,List.replicate_succ,List.zipWith_cons_cons,add_zero] at *
      rw [ih]
  have ht := hi_ok 6 (List.replicate n 0)
  rw [List.length_replicate] at ht
  intro i hi'
  have he := hp (read n i)
  rw [read_len] at he
  simp only [ht _ hi',he]

lemma plus_neg (x z : List ℤ) : plus x (z.map Neg.neg) = minus x z := by
  induction x generalizing z with
  | nil => rfl
  | cons a x ih =>
    cases z with
    | nil => rfl
    | cons b z =>
      simp only [plus, minus, List.map_cons, List.zipWith_cons_cons, sub_eq_add_neg] at *
      rw [ih]

def rowMask (k : Kind) (f : ℤ → Bool) :=
  tab f (List.replicate k.weak k.low ++ List.replicate (14-k.weak) 2) 0

lemma dot_repl (a : ℤ) (x : List ℤ) :
    dot (List.replicate x.length a) x = a * x.sum := by
  induction x with
  | nil => simp [dot]
  | cons b x ih =>
    simp only [dot,List.length_cons,List.replicate_succ,List.zipWith_cons_cons,
      List.sum_cons,mul_add] at *
    rw [ih]

lemma dot_kind (a : ℤ) (m n : ℕ) (x : List ℤ) (hx : x.length = m+n) :
    dot (List.replicate m a ++ List.replicate n 2) x =
      a*x.sum + (2-a)*(x.drop m).sum := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add] at hx
    rw [List.replicate_zero, List.nil_append, ← hx,dot_repl,List.drop_zero]
    ring
  | succ m ih =>
    cases x with
    | nil => simp at hx; omega
    | cons b x =>
      have ht := ih x (by simp at hx;omega)
      simp only [dot,List.replicate_succ,List.cons_append,List.zipWith_cons_cons,
        List.sum_cons,List.drop_succ_cons] at *
      rw [ht]
      ring

lemma rowMask_ok (k : Kind) (f : ℤ → Bool) :
    Holds 14 (fun x => f (k.value x)) (rowMask k f) := by
  have hk : k.weak ≤ 14 := by cases k <;> decide
  have hn : k.weak+(14-k.weak) = 14 := by omega
  have h := tab_ok f (List.replicate k.weak k.low ++ List.replicate (14-k.weak) 2) 0
  rw [List.length_append, List.length_replicate,List.length_replicate,hn] at h
  intro i hi'
  rw [rowMask,h _ hi']
  dsimp only
  rw [zero_add, dot_kind _ _ _ _ ((read_len _ _).trans hn.symm)]
  rfl

end Bits

namespace Tree

def verify : Tree → ℕ → Bool
  | .leaf k, a => (2 * pop (a &&& rowMask k (fun v => decide (v ≤ 12)))).ble k.extra
  | .branch z l r, a =>
    l.verify (a &&& hi 12 (List.ofFn z)) &&
    r.verify (a &&& hi 0 ((List.ofFn z).map Neg.neg))

theorem verify_ok (t : Tree) (p : List ℤ → Bool) (a : ℕ) (ha : Holds 14 p a)
    (hv : t.verify a = true) : t.Checks p := by
  induction t generalizing p a with
  | leaf k =>
    have he : Holds 14 (k.miss p) (a &&& rowMask k (fun v => decide (v ≤ 12))) := by
      intro i h
      rw [Nat.testBit_and,ha _ h,rowMask_ok k _ _ h]
      rfl
    rw [verify,Nat.ble_eq,he.pop_eq] at hv
    exact hv
  | branch z l r hl hr =>
    rw [verify,Bool.and_eq_true] at hv
    rw [Checks]
    refine ⟨hl _ _ ?_ hv.1, hr _ _ ?_ hv.2⟩
    · have h := hi_ok 12 (List.ofFn z)
      rw [List.length_ofFn] at h
      intro i hi'
      rw [Nat.testBit_and,ha _ hi',h _ hi']
      rfl
    · have h := hi_ok 0 ((List.ofFn z).map Neg.neg)
      rw [List.length_map,List.length_ofFn] at h
      intro i hi'
      simp only [Nat.testBit_and,ha _ hi',h _ hi',plus_neg,no]

end Tree
end Spencer.Exact14
