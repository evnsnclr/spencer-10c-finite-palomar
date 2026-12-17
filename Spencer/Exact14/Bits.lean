module


/-!
# Kernel-reducible counting of binary digits

Pair adjacent base-two digits into base-four digits holding their sum,
then repeat with the new digits. After four steps the total is the
residue modulo 65535. The straight-line implementation uses only
primitive natural-number arithmetic and bitwise operations.
-/

@[expose] public section

namespace Spencer.Exact14.Bits

def sumD (d : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => x % (2^d) + sumD d n (x / (2^d))

def alternating (d n : Nat) := (2^((d+d)*n) - 1) / (2^d+1)

def step (d n x : Nat) :=
  (x &&& alternating d n) + ((x >>> d) &&& alternating d n)

private theorem decomp {x a : Nat} (ha : 0 < a) (h : a ≤ x) :
    x - 1 = a - 1 + (x - a) := by omega

theorem alt_mul (d n : Nat) :
    (2^d+1)*alternating d n = 2^((d+d)*n)-1 := by
  unfold alternating
  have h : 2^d+1 ∣ 2^((d+d)*n)-1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨2^d-1+2^(d+d)*u, ?_⟩
      rw [Nat.mul_add (2^d+1), ← Nat.mul_self_sub_mul_self_eq, Nat.one_mul,
        Nat.mul_left_comm (2^d+1), ← hu, Nat.mul_sub_one, Nat.mul_succ, Nat.pow_add]
      have h1 := Nat.two_pow_pos ((d+d)*n)
      have h3 : 2^(d+d) ≤ 2^(d+d)*2^((d+d)*n) := Nat.le_mul_of_pos_right _ h1
      rw [Nat.mul_comm (2^((d+d)*n)), ← Nat.pow_add 2 d d]
      exact decomp (Nat.two_pow_pos _) h3
  exact Nat.mul_div_cancel' h

theorem alt_succ (d n : Nat) :
    alternating d (n+1) = 2^d-1 + 2^(d+d) * alternating d n := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (2^d))
  rw [alt_mul, Nat.mul_add (2^d+1), ← Nat.mul_self_sub_mul_self_eq, Nat.one_mul,
    Nat.mul_left_comm (2^d+1), alt_mul, Nat.mul_sub_one, Nat.mul_succ, Nat.pow_add]
  have h1 := Nat.two_pow_pos ((d+d)*n)
  have h3 : 2^(d+d) ≤ 2^(d+d)*2^((d+d)*n) := Nat.le_mul_of_pos_right _ h1
  rw [Nat.mul_comm (2^((d+d)*n)), ← Nat.pow_add 2 d d]
  exact decomp (Nat.two_pow_pos _) h3

theorem mask_succ (d n x : Nat) :
    x &&& alternating d (n+1) =
      x % 2^d + 2^(d+d) * (x / 2^(d+d) &&& alternating d n) := by
  have lt : 2^d-1 < 2^(d+d) := by
    have h := Nat.two_pow_pos d
    rw [Nat.pow_add]
    have := Nat.le_mul_of_pos_right (2^d) h
    omega
  rw [← Nat.mod_add_div (x &&& alternating d (n+1)) (2^(d+d)),
    Nat.and_mod_two_pow, Nat.and_div_two_pow, alt_succ, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt lt, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt lt, Nat.zero_add, Nat.and_two_pow_sub_one_eq_mod,
    Nat.pow_add, Nat.mod_mul_left_mod]

theorem step_succ (d n x : Nat) :
    step d (n+1) x = x % 2^d + x / 2^d % 2^d + 2^(d+d) * step d n (x / 2^(d+d)) := by
  rw [step, step, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    mask_succ, mask_succ, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    Nat.mul_comm (2^d) (2^(d+d)), Nat.mul_add]
  omega

theorem step_spec (d : Nat) (hd : 0 < d) (n x : Nat) :
    step d n x < 2^((d+d)*n) ∧
    sumD (d+d) n (step d n x) = sumD d (2*n) x := by
  induction n generalizing x with
  | zero => simp [step, alternating, sumD]
  | succ n ih =>
    have h2 : 2 ≤ 2^d := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    have lo : x % 2^d + x / 2^d % 2^d < 2^(d+d) := by
      have := Nat.mod_lt x (Nat.two_pow_pos d)
      have := Nat.mod_lt (x / 2^d) (Nat.two_pow_pos d)
      have := Nat.mul_le_mul_right (2^d) h2
      rw [Nat.pow_add]
      omega
    obtain ⟨h,e⟩ := ih (x / 2^(d+d))
    rw [step_succ]
    constructor
    · rw [Nat.mul_succ, Nat.pow_add 2 ((d+d)*n), Nat.mul_comm (2^((d+d)*n))]
      have h' := Nat.mul_le_mul_left (2^(d+d)) h
      rw [Nat.mul_succ] at h'
      omega
    · rw [sumD, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lo,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt lo,
        Nat.zero_add, e, Nat.mul_succ]
      conv => rhs; rw [sumD, sumD, Nat.div_div_eq_div_mul, ← Nat.pow_add]
      rw [Nat.add_assoc]

theorem sumD_mod (d n x : Nat) (h : x < 2^(d*n)) :
    sumD d n x % (2^d-1) = x % (2^d-1) := by
  induction n generalizing x with
  | zero => simp at h; simp [h,sumD]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm] at h
    have h' : x / 2^d < 2^(d*n) := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)).mpr
      (by rwa [Nat.mul_comm])
    rw [sumD, Nat.add_mod, ih _ h', ← Nat.add_mod]
    conv => rhs; lhs; rw [← Nat.mod_add_div x (2^d)]
    have hh : 2^d * (x / 2^d) = x / 2^d + (2^d-1) * (x / 2^d) := by
      rw [Nat.sub_mul, Nat.one_mul]
      have := Nat.le_mul_of_pos_left (x / 2^d) (Nat.two_pow_pos d)
      omega
    rw [hh, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

theorem sumD_bits_le (n x : Nat) : sumD 1 n x ≤ n := by
  induction n generalizing x with
  | zero => simp [sumD]
  | succ n ih =>
    rw [sumD]
    have := Nat.mod_lt x (Nat.two_pow_pos 1)
    have := ih (x / 2^1)
    omega

def pop (x : Nat) :=
  step 8 1024 (step 4 2048 (step 2 4096 (step 1 8192 x))) % 65535

set_option exponentiation.threshold 20000 in
theorem pop_eq (x : Nat) : pop x = sumD 1 16384 x := by
  let a := step 1 8192 x
  let b := step 2 4096 a
  let c := step 4 2048 b
  let e := step 8 1024 c
  have h1 : sumD 2 8192 a = sumD 1 16384 x := (step_spec 1 (by decide) 8192 x).2
  have h2 : sumD 4 4096 b = sumD 2 8192 a := (step_spec 2 (by decide) 4096 a).2
  have h3 : sumD 8 2048 c = sumD 4 4096 b := (step_spec 4 (by decide) 2048 b).2
  have h4 : sumD 16 1024 e = sumD 8 2048 c := (step_spec 8 (by decide) 1024 c).2
  have he : e < 2^(16*1024) := (step_spec 8 (by decide) 1024 c).1
  have h5 : sumD 16 1024 e % 65535 = pop x := sumD_mod _ _ _ he
  rw [h4,h3,h2,h1,Nat.mod_eq_of_lt (by have := sumD_bits_le 16384 x; omega)] at h5
  exact h5.symm

end Spencer.Exact14.Bits
