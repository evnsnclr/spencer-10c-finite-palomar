module

public import Spencer.Exact14.AngleLaw
public import Spencer.Exact14.Flip

@[expose] public section

/-!
# Checking all relative signs for fixed coefficient magnitudes

All input magnitudes are nonnegative. The first nonzero position in a
column stays positive. Within identical columns the relative signs are
ordered. A row sign symmetry condition uses a weighted count for the
four possible relative orientations. A branch with too little remaining
weight to satisfy that condition is ignored.
-/

namespace Spencer.Exact14.Angle
open Bits Spencer14.Profile

def scale (v : ℤ) := if v = 0 then 0 else if |v| = 2 then 16 else 1

def mass (v : Vec) := scale v.1 * scale v.2.1 * scale v.2.2

def freeB (v : Vec) : Bool := decide (v.1 ≠ 0 ∧ v.2.1 ≠ 0)

def freeC (v : Vec) : Bool := decide ((v.1 ≠ 0 ∨ v.2.1 ≠ 0) ∧ v.2.2 ≠ 0)

def same (v : Vec) (l : List Vec) : Bool := l.head? == some v

def admissible (a b c : Kind) (u v w t : ℕ) : Bool :=
  if a == b && b == c then v.ble u && w.ble v && t.ble w
  else v.ble u && (w+t).ble (u+v) && (!(a == b) || t.ble w)

def possible (a b c : Kind) (d u v w t : ℕ) : Bool :=
  if a == b && b == c then v.ble (u+d) && w.ble (v+d) && t.ble (w+d)
  else v.ble (u+d) && (w+t).ble (u+v+d) && (!(a == b) || t.ble (w+d))

def walk (a b c : Kind) (x : ℕ) :
    List Vec → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, u, v, w, t, y, z => !(admissible a b c u v w t) || masks a b c x y z
  | j::l, lo, u, v, w, t, y, z =>
    let f := mass j
    let q := same j l
    let y' := changeBit 14 l.length y
    let z' := changeBit 14 l.length z
    !(possible a b c ((j::l).map mass).sum u v w t) ||
      ((!(lo.ble 0) || walk a b c x l 0 (u+f) v w t y z) &&
       (!(lo.ble 1 && freeC j) || walk a b c x l (if q then 1 else 0) u (v+f) w t y z') &&
       (!(lo.ble 2 && freeB j) || walk a b c x l (if q then 2 else 0) u v (w+f) t y' z) &&
       (!(freeB j && freeC j) || walk a b c x l (if q then 3 else 0) u v w (t+f) y' z'))

def base (l : List Vec) (p : Vec → ℤ) := tab accept (l.map p) 0

def run (a b c : Kind) (l : List Vec) :=
  walk a b c (base l Prod.fst) l 0 0 0 0 0
    (base l fun v => v.2.1) (base l fun v => v.2.2)

end Spencer.Exact14.Angle
