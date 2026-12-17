module

public import Spencer.Suffix

@[expose] public section

/-!
# The order-13 lower witness

This ternary matrix was found by searching 12-coordinate antipodal covers
and erasing two entries. All 8192 signings are tested by kernel reduction.
-/
namespace Spencer.Lower13
open Spencer.Suffix

def A : Fin 13 → Fin 13 → ℤ := ![
    ![1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 0],
    ![1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 0],
    ![-1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 0],
    ![-1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 0],
    ![-1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 0],
    ![1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 0],
    ![1, 1, -1, -1, -1, -1, -1, 0, -1, -1, 0, 1, 0],
    ![-1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 0],
    ![1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 0],
    ![1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 0],
    ![-1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 0],
    ![1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 0],
    ![-1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 0]]

def rows : List (List ℤ) := [
    [1, -1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, 0],
    [1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 0],
    [-1, 1, 1, -1, -1, -1, 1, -1, -1, 1, 1, 1, 0],
    [-1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 0],
    [-1, 1, -1, 1, -1, 1, -1, -1, -1, 1, -1, 1, 0],
    [1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 0],
    [1, 1, -1, -1, -1, -1, -1, 0, -1, -1, 0, 1, 0],
    [-1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 0],
    [1, 1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 0],
    [1, -1, 1, 1, -1, -1, -1, 1, -1, 1, -1, 1, 0],
    [-1, -1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 0],
    [1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, 0],
    [-1, -1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, 0]]

theorem table : rows = List.ofFn (fun i => List.ofFn (A i)) := by rfl

def hits (x r : List ℤ) : Bool :=
  decide (6 ≤ |(List.zipWith (· * ·) r x).sum|)

def missed (x : List ℤ) : Bool := !(rows.any (hits x))

set_option maxHeartbeats 16000000 in
theorem no_misses : count missed 13 [] = 0 := by decide +kernel

theorem inside : ∀ i j, |A i j| ≤ 1 := by decide +kernel

end Spencer.Lower13
