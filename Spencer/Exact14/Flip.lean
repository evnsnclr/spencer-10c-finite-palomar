module

public import Spencer.Exact14.Tests

@[expose] public section

/-!
# Negating one coordinate of a row

A relative sign change exchanges adjacent blocks in the binary truth
table. The mask selecting the lower half of each block is a periodic
string of alternating zeros and ones.
-/

namespace Spencer.Exact14.Bits

def stripe (n d : Nat) := (2^(2^n)-1) / (2^(2^d)+1)

def changeBit (n d x : Nat) :=
  ((x &&& stripe n d) <<< (2^d)) ||| ((x >>> (2^d)) &&& stripe n d)

theorem alt_bit (d m i : Nat) (hi : i < (2^d+2^d)*m) :
    (alternating (2^d) m).testBit i = !(i.testBit d) := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    have hlt : 2^(2^d)-1 < 2^(2^d+2^d) := by
      have h := Nat.two_pow_pos (2^d)
      have := Nat.le_mul_of_pos_right (2^(2^d)) h
      rw [Nat.pow_add]
      omega
    rw [alt_succ, Nat.add_comm, Nat.testBit_two_pow_mul_add _ hlt]
    split
    next h =>
      rw [Nat.testBit_two_pow_sub_one]
      by_cases hh : i < 2^d
      · simp [hh,Nat.testBit_lt_two_pow hh]
      · have hi' : i < 2^(d+1) := by rw [Nat.pow_succ]; omega
        rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt hh) hi']
        simp [hh]
    next h =>
      rw [Nat.mul_succ] at hi
      rw [ih _ (by omega)]
      have he := Nat.testBit_two_pow_add_gt (Nat.lt_succ_self d) (i-(2^d+2^d))
      rw [Nat.pow_succ,Nat.mul_two, Nat.add_sub_of_le (Nat.le_of_not_lt h)] at he
      rw [he]

theorem stripe_bit {n d i : Nat} (hd : d < n) (hi : i < 2^n) :
    (stripe n d).testBit i = !(i.testBit d) := by
  have he : 2^n = (2^d+2^d)*2^(n-(d+1)) := by
    rw [← Nat.mul_two,← Nat.pow_succ,← Nat.pow_add, Nat.add_sub_of_le hd]
  unfold stripe
  rw [he]
  apply alt_bit
  rwa [← he]

theorem xor_no_carry (d i : Nat) (h : i.testBit d = false) :
    i ^^^ 2^d = 2^d+i := by
  induction d generalizing i with
  | zero =>
    have h0 : i % 2 = 0 := by
      simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_zero,Nat.div_one,
        decide_eq_false_iff_not] at h
      omega
    have ha : (i ^^^ 2^0) / 2 = i / 2 := by rw [Nat.xor_div_two]; simp
    have hb : (i ^^^ 2^0) % 2 = 1 := by rw [← Nat.pow_one 2, Nat.xor_mod_two_pow]; simp [h0]
    omega
  | succ d ih =>
    rw [Nat.testBit_add_one] at h
    have ha : (i ^^^ 2^(d+1)) / 2 = 2^d + i / 2 := by
      rw [Nat.xor_div_two, Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
      exact ih _ h
    have hb : (i ^^^ 2^(d+1)) % 2 = i % 2 := by
      rw [← Nat.pow_one 2, Nat.xor_mod_two_pow, Nat.pow_one, Nat.pow_succ]
      simp
    rw [Nat.pow_succ] at *
    omega

theorem xor_carry (d i : Nat) (h : i.testBit d = true) :
    i ^^^ 2^d = i-2^d := by
  have hu : (i ^^^ 2^d).testBit d = false := by
    rw [Nat.testBit_xor, Nat.testBit_two_pow_self, h]
    rfl
  have ht := xor_no_carry _ _ hu
  rw [Nat.xor_assoc, Nat.xor_self,Nat.xor_zero] at ht
  omega

theorem changeBit_ok {n d i : Nat} (hd : d < n) (hi : i < 2^n) (x : Nat) :
    (changeBit n d x).testBit i = x.testBit (i ^^^ 2^d) := by
  rw [changeBit,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_and,Nat.testBit_shiftRight,stripe_bit hd hi,stripe_bit hd (Nat.lt_of_le_of_lt (Nat.sub_le i (2^d)) hi)]
  by_cases h : 2^d ≤ i
  · have e := Nat.testBit_two_pow_add_eq (i-2^d) d
    rw [Nat.add_sub_of_le h] at e
    cases hb : i.testBit d with
    | false =>
      rw [xor_no_carry _ _ hb]
      simp [← e,hb]
    | true =>
      rw [xor_carry _ _ hb]
      simp [← e,hb,h]
  · have hb := Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)
    rw [xor_no_carry _ _ hb]
    simp [h,hb]

theorem read_xor {m d : Nat} (h : m ≤ d) (i : Nat) : read m (i ^^^ 2^d) = read m i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [read,read,Nat.testBit_xor,Nat.testBit_two_pow_of_ne (by omega), ih (by omega)]
    simp

theorem dot_toggle (x y : List Int) (w : Int) (i : Nat) :
    dot (x ++ w :: y) (read (x.length + (y.length+1)) (i ^^^ 2^y.length)) =
      dot (x ++ (-w) :: y) (read (x.length + (y.length+1)) i) := by
  induction x with
  | nil =>
    rw [List.nil_append, List.nil_append, List.length_nil, Nat.zero_add, read, read,
      read_xor (Nat.le_refl y.length), Nat.testBit_xor, Nat.testBit_two_pow_self]
    cases i.testBit y.length <;> simp [dot]
  | cons a x ih =>
    rw [List.cons_append,List.cons_append,List.length_cons,Nat.succ_add,read,read,
      Nat.testBit_xor,Nat.testBit_two_pow_of_ne
        (show y.length ≠ x.length + (y.length+1) by omega),Bool.xor_false]
    simp only [dot,List.zipWith_cons_cons,List.sum_cons] at ih ⊢
    rw [ih]

theorem flip_ok (p : Int → Bool) (x y : List Int) (w : Int) (n a : Nat)
    (hn : n = x.length + (y.length+1))
    (ha : Holds n (fun s => p (dot (x ++ w :: y) s)) a) :
    Holds n (fun s => p (dot (x ++ (-w) :: y) s)) (changeBit n y.length a) := by
  intro i hi
  have hd : y.length < n := by omega
  rw [changeBit_ok hd hi, ha _ (Nat.xor_lt_two_pow hi
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hd))]
  dsimp only
  rw [hn,dot_toggle]

end Spencer.Exact14.Bits
