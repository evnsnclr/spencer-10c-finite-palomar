module

public import Spencer.Exact14.Gains
public import Spencer.Exact14.Weights
public import Spencer.Exact14.Bits
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Selecting the sharpest correction for a triple

For fixed total edge weight, choose the multiplicity at which the
pointwise correction is largest. Consecutive linear functions cross at
600000 (2k − 1) / (k (k + 1)). Thus the integer-bounded checks require
only one comparison per triple after locating the interval.
-/
namespace Spencer.Exact14

namespace Angle

def active (s : ℕ) : ℕ :=
  if 157143 ≤ s then
    if 210000 ≤ s then (if 250000 ≤ s then 3 else 4)
    else (if 180000 ≤ s then 5 else 6)
  else if 103637 ≤ s then
    if 125000 ≤ s then (if 139286 ≤ s then 7 else 8)
    else (if 113334 ≤ s then 9 else 10)
  else if 88462 ≤ s then (if 95455 ≤ s then 11 else 12)
  else (if 82418 ≤ s then 13 else 14)

def mulK (k : ℕ) := k * (k - 2)

lemma active_pos (s : ℕ) : 0 < mulK (active s) := by
  unfold active
  split_ifs <;> decide

set_option maxHeartbeats 1500000 in
lemma active_max (s k : ℕ) (hl : 3 ≤ k) (hh : k ≤ 14) :
    mulK (active s) * (k*s-600000) ≤ mulK k * (active s*s-600000) := by
  unfold active mulK
  interval_cases k <;> split_ifs <;> omega

def fast (g s p t : ℕ) : Bool :=
  let k := active s
  (mulK k * (2*g) + 12*(k*s-600000)*t).ble (mulK k * p)

lemma fast_ok {g s p t : ℕ} (h : fast g s p t = true) (k : ℕ)
    (hl : 3 ≤ k) (hh : k ≤ 14) :
    mulK k * (2*g) + 12*(k*s-600000)*t ≤ mulK k * p := by
  simp only [fast, Nat.ble_eq] at h
  apply Nat.le_of_mul_le_mul_left _ (active_pos s)
  calc
    _ = mulK k * (mulK (active s) * (2*g)) +
        12 * (mulK (active s) * (k*s-600000)) * t := by ring
    _ ≤ mulK k * (mulK (active s) * (2*g)) +
        12 * (mulK k * (active s*s-600000)) * t := by
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (active_max s k hl hh))) _
    _ = mulK k * (mulK (active s) * (2*g) + 12*(active s*s-600000)*t) := by ring
    _ ≤ mulK k * (mulK (active s) * p) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

def check (a b c : Kind) (p q r t : ℕ) : Bool :=
  let u := weight a b p
  let v := weight a c q
  let w := weight b c r
  fast (gain a b c) (u+v+w) (u*p+v*q+w*r) t

theorem check_ok {a b c : Kind} {p q r t : ℕ} (h : check a b c p q r t = true) :
    TripleBound weight a b c p q r t :=
  fun k hl hh => fast_ok h k hl hh

def masks (a b c : Kind) (x y z : ℕ) :=
  check a b c (Bits.pop (x &&& y)) (Bits.pop (x &&& z)) (Bits.pop (y &&& z))
    (Bits.pop ((x &&& y) &&& z))

end Angle
end Spencer.Exact14
