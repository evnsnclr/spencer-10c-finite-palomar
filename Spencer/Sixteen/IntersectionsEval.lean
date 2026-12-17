module

public import Spencer.Sixteen.IntersectionsKinds
public import Mathlib.Algebra.Order.Group.Abs

@[expose] public section

/-!
# A binomial formula for triple intersections of sign balls

Each of four blocks consists of identical columns up to sign reversal.
For each row, the number of positive summands must lie in an outer band.
-/
namespace Spencer16.Profile
open Finset Kind
open Spencer14.Profile (Vec law law_append law_perm law_replicate block)

def test3 (v : Vec) := if 8 ≤ |v.1| ∧ 8 ≤ |v.2.1| ∧ 8 ≤ |v.2.2| then 1 else 0

def band (x : ℕ) : Bool := x.ble 4 || Nat.ble 12 x

def hit (x y z : ℕ) : ℕ := if band x && band y && band z then 1 else 0

def sumBin (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | i+1 => (n.choose (i+1)) * f (i+1) + sumBin n f i

def sumB (n : ℕ) (f : ℕ → ℕ) := sumBin n f n

def eval3 (a b c d : ℕ) :=
  sumB a fun i => sumB b fun j => sumB c fun k => sumB d fun l =>
    hit (i+j+k+l) (i+j+(c-k)+(d-l)) (i+(b-j)+k+(d-l))

lemma sumBin_eq (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    sumBin n f k = ∑ j ∈ range (k+1), n.choose j * f j := by
  induction k with
  | zero => simp [sumBin]
  | succ k ih => rw [sumBin,ih,sum_range_succ _ (k+1),add_comm]

lemma sumB_eq (n : ℕ) (f : ℕ → ℕ) : sumB n f = ∑ j ∈ range (n+1), n.choose j * f j :=
  sumBin_eq _ _ _

lemma hit_eq (x y z : ℕ) :
    hit x y z = test3 (2*(x:ℤ)-16, 2*(y:ℤ)-16, 2*(z:ℤ)-16) := by
  have h (t : ℕ) : band t = true ↔ 8 ≤ |2*(t:ℤ)-16| := by
    simp [band,Nat.ble_eq,le_abs]
    omega
  simp [hit,test3,h,and_assoc]

lemma eval3_eq (a b c d : ℕ) (hn : a+b+c+d = 16) :
    law ((core a b c d).map vec) test3 0 = eval3 a b c d := by
  simp only [core,List.map_append,List.map_replicate,law_append,law_replicate,
    block,eval3,sumB_eq]
  refine Finset.sum_congr rfl (fun i _ => congrArg (a.choose i * ·) ?_)
  refine Finset.sum_congr rfl (fun j hj => congrArg (b.choose j * ·) ?_)
  refine Finset.sum_congr rfl (fun k hk => congrArg (c.choose k * ·) ?_)
  refine Finset.sum_congr rfl (fun l hl => congrArg (d.choose l * ·) ?_)
  rw [hit_eq]
  apply congrArg test3
  simp only [mem_range] at hj hk hl
  simp only [add_zero,vec,Prod.smul_mk,Prod.mk_add_mk,zsmul_eq_mul,Int.cast_id,mul_one,
    mul_neg,Prod.mk.injEq]
  omega

lemma triple_card (r s t : Ω) :
    let l := profile r s t
    (C r ∩ C s ∩ C t).card = eval3 (l.count aaa) (l.count aab) (l.count aba) (l.count abb) := by
  have hset : C r ∩ C s ∩ C t =
      univ.filter fun b => 8 ≤ |∑ j, signOf r j * signOf b j| ∧
        8 ≤ |∑ j, signOf s j * signOf b j| ∧ 8 ≤ |∑ j, signOf t j * signOf b j| := by
    ext b; simp [C]
  have hcard : (C r ∩ C s ∩ C t).card = total (column r s t) univ test3 := by
    rw [hset,Finset.card_filter]
    simp only [total,partialSum_column,test3]
  dsimp only
  rw [hcard,profile_law,law_perm ((profile_sorted _).map vec)]
  exact eval3_eq _ _ _ _ (count_sum r s t)

end Spencer16.Profile
