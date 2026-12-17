module

public import Spencer.Exact14.Bits

@[expose] public section

/-!
# Truth tables for integer linear forms

The highest index of a binary number records the sign of the first
coordinate. A zero digit means positive. We use one natural number to
store the truth value for every possible signing. A cached recursion
computes these numbers without recomputing the same partial sums.
-/

namespace Spencer.Exact14.Bits

def read : Nat → Nat → List Int
  | 0, _ => []
  | n+1, i => (if i.testBit n then -1 else 1) :: read n i

theorem read_len (n i : Nat) : (read n i).length = n := by
  induction n <;> simp [read, *]

theorem read_high {m n : Nat} (h : m ≤ n) (i : Nat) :
    read m (2^n+i) = read m i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [read, read, Nat.testBit_two_pow_add_gt (by omega), ih (by omega)]

def Holds (n : Nat) (p : List Int → Bool) (a : Nat) : Prop :=
  ∀ i < 2^n, a.testBit i = p (read n i)

def join (n a b : Nat) := (a % (2^(2^n))) ||| (b <<< (2^n))

theorem join_ok {n a b : Nat} {p : List Int → Bool}
    (ha : Holds n (fun x => p (1 :: x)) a)
    (hb : Holds n (fun x => p (-1 :: x)) b) :
    Holds (n+1) p (join n a b) := by
  intro i hi
  rw [join, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, read]
  by_cases h : i < 2^n
  · simp [h,Nat.not_le_of_lt h,Nat.testBit_lt_two_pow h,ha i h]
  · have hh := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt h) hi
    rw [hh, decide_eq_false h, decide_eq_true (Nat.le_of_not_lt h)]
    have he : read n i = read n (i - 2^n) := by
      have eq := read_high (Nat.le_refl n) (i-2^n)
      rwa [Nat.add_sub_of_le (Nat.le_of_not_lt h)] at eq
    have ht : i - 2^n < 2^n := by rw [Nat.pow_succ] at hi; omega
    simp [he,hb _ ht]

def remember (p : Int → Nat) (x : Int) : Nat :=
  if 0 ≤ x+28 ∧ x+28 < 57 then
    ((((List.range 57).map (fun (i : Nat) (_ : Unit) => p ((i:Int)-28)))[(x+28).toNat]?).getD (fun _ => 0)) ()
  else p x

theorem remember_eq (p : Int → Nat) (x : Int) : remember p x = p x := by
  unfold remember
  split
  · have hl : (x+28).toNat < 57 := by omega
    have he : (((x+28).toNat : Int)-28) = x := by omega
    rw [List.getElem?_map, List.getElem?_range hl, Option.map_some, Option.getD_some, he]
  · rfl

def dot (v x : List Int) := (List.zipWith (· * ·) v x).sum

def tab (p : Int → Bool) : List Int → Int → Nat
  | [], z => if p z then 1 else 0
  | a :: v, z => join v.length (remember (tab p v) (z+a)) (remember (tab p v) (z-a))

theorem tab_ok (p : Int → Bool) (v : List Int) (z : Int) :
    Holds v.length (fun x => p (z + dot v x)) (tab p v z) := by
  induction v generalizing z with
  | nil =>
    intro i h
    have hi : i = 0 := by simpa using h
    subst i
    cases hp : p z <;> simp [tab,read,dot,hp]
  | cons a v ih =>
    rw [tab,remember_eq,remember_eq,List.length_cons]
    apply join_ok
    · simpa only [dot,List.zipWith_cons_cons,List.sum_cons,Int.mul_one,Int.add_assoc] using ih (z+a)
    · simpa only [dot,List.zipWith_cons_cons,List.sum_cons,Int.mul_neg,Int.mul_one,
        Int.sub_eq_add_neg,Int.add_assoc] using ih (z-a)

end Spencer.Exact14.Bits
