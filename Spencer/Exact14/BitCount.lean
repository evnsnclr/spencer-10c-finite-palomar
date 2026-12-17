module

public import Spencer.Exact14.Tests
public import Spencer.Suffix

@[expose] public section

/-!
# From truth tables to counts on the full cube
-/

namespace Spencer.Exact14.Bits
open Suffix

lemma count_split (p : List ℤ → Bool) (n : ℕ) (z : List ℤ) :
    count p (n+1) z =
      count (fun x => p (1::x)) n z + count (fun x => p (-1::x)) n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [count, ih, ih]
    conv => rhs; rw [count,count]
    omega

lemma sumD_add (m n a : ℕ) :
    sumD 1 (m+n) a = sumD 1 m a + sumD 1 n (a / 2^m) := by
  induction m generalizing a with
  | zero => simp [sumD]
  | succ m ih =>
    rw [Nat.succ_add, sumD, ih]
    conv => rhs; rw [sumD]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm 1 m, Nat.add_assoc]

theorem Holds.count_eq {n a : ℕ} {p : List ℤ → Bool} (h : Holds n p a) :
    sumD 1 (2^n) a = count p n [] := by
  induction n generalizing a p with
  | zero =>
    have ht := h 0 (by decide)
    have : (a % 2 = 1) = (p [] = true) := by
      simpa only [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_zero, Nat.div_one,
        read, decide_eq_true_eq] using congrArg (· = true) ht
    rw [Nat.pow_zero, sumD, count, sumD, Nat.pow_one, Nat.add_zero]
    simp only [← this]
    split <;> omega
  | succ n ih =>
    have hl : Holds n (fun x => p (1::x)) a := by
      intro i hi
      have hi' : i < 2^(n+1) := by rw [Nat.pow_succ]; omega
      simpa only [read, Nat.testBit_lt_two_pow hi, Bool.false_eq_true, ↓reduceIte] using h i hi'
    have hr : Holds n (fun x => p (-1::x)) (a / 2^(2^n)) := by
      intro i hi
      have hi' : 2^n+i < 2^(n+1) := by rw [Nat.pow_succ]; omega
      rw [← Nat.testBit_add, Nat.add_comm, h _ hi', read, read_high (Nat.le_refl _),
        Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
      rfl
    rw [count_split, Nat.pow_succ, Nat.mul_two, sumD_add, ih hl, ih hr]

theorem Holds.pop_eq {a : ℕ} {p : List ℤ → Bool} (h : Holds 14 p a) :
    pop a = count p 14 [] := by
  rw [Bits.pop_eq]
  exact h.count_eq

end Spencer.Exact14.Bits
