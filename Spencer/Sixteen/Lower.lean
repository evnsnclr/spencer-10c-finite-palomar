module

public import Spencer.Sixteen.Defs
public import Spencer.Exact14.BitCount
public import Mathlib.Data.Matrix.Basic

@[expose] public section

/-!
# The punctured Hadamard lower witness at order sixteen

The sixteen ternary rows come from the covering-code construction
recorded in EinsteinArena thread 263. We enumerate all 65,536 signs
with integer bit masks, checking the full enumeration in the kernel.
-/

namespace Spencer16
open Spencer.Suffix Spencer.Exact14.Bits

namespace Lower

def A : Fin 16 → Fin 16 → ℤ := ![
    ![1, -1, 1, -1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 0],
    ![-1, -1, 1, 1, -1, 1, 1, -1, -1, 1, 1, -1, -1, 1, 1, 0],
    ![-1, 1, -1, -1, -1, 1, -1, -1, -1, 1, -1, -1, 1, -1, -1, 0],
    ![1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 0],
    ![-1, 1, -1, 1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, 0],
    ![1, 1, -1, -1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 0],
    ![-1, -1, 1, -1, -1, -1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 0],
    ![-1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
    ![1, -1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, -1, 1, 0],
    ![-1, 1, -1, 1, 1, -1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 0],
    ![1, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 0],
    ![1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 0],
    ![1, 1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 0],
    ![-1, -1, 1, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 0],
    ![-1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 0],
    ![1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1, -1, -1, 0]]

def rows := List.ofFn fun i => List.ofFn (A i)

def small (v : ℤ) := decide (|v| < 7)

def missed (R : List (List ℤ)) (x : List ℤ) :=
  R.all fun r => small (dot r x)

def mask : List (List ℤ) → ℕ
  | [] => 2^(2^16)-1
  | r::R => tab small r 0 &&& mask R

lemma mask_ok (R : List (List ℤ)) (h : ∀ r ∈ R, r.length = 16) :
    Holds 16 (missed R) (mask R) := by
  induction R with
  | nil =>
    intro i hi
    rw [mask,Nat.testBit_two_pow_sub_one]
    simp only [hi,decide_true]
    rfl
  | cons r R ih =>
    have ht := tab_ok small r 0
    rw [h _ (List.mem_cons_self ..)] at ht
    have hr := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    intro i hi
    rw [mask,Nat.testBit_and,ht i hi,hr i hi]
    simp only [zero_add,missed,List.all_cons]

set_option maxHeartbeats 16000000 in
theorem exhausted : mask rows = 0 := by decide +kernel

lemma no_misses : count (missed rows) 16 [] = 0 := by
  have h : ∀ r ∈ rows, r.length = 16 := by
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact List.length_ofFn
  have hz (n : ℕ) : sumD 1 n 0 = 0 := by induction n <;> simp [sumD, *]
  rw [← (mask_ok _ h).count_eq,exhausted,hz]

theorem inside : ∀ i j, |A i j| ≤ 1 := by decide +kernel

theorem hit_word (b : Ω) : ∃ i, 7 ≤ |∑ j, A i j * word b j| := by
  by_contra! h
  have hw : missed rows (List.ofFn (word b)) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    simpa only [small,dot,decide_eq_true_eq,zip_ofFn,List.sum_ofFn] using h i
  rw [test_false no_misses b] at hw
  contradiction

noncomputable def witness : Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun i j => (A i j : ℝ)

theorem witness_entries : ∀ i j, |witness i j| ≤ 1 := by
  intro i j
  change |(A i j : ℝ)| ≤ 1
  exact_mod_cast inside i j

theorem lower_bound (x : Fin 16 → ℝ) (hx : ∀ j, x j = 1 ∨ x j = -1) :
    ∃ i, 7 ≤ |∑ j, witness i j * x j| := by
  classical
  let b : Fin 16 → Bool := fun j => decide (x j = 1)
  have he : ∀ j, (word b j : ℝ) = x j := by
    intro j
    rcases hx j with h | h <;> norm_num [word, sgn, b, h]
  obtain ⟨i, hi⟩ := hit_word b
  refine ⟨i, ?_⟩
  change 7 ≤ |∑ j, (A i j : ℝ) * x j|
  have h := (Int.cast_le (R := ℝ)).mpr hi
  simpa only [Int.cast_ofNat, Int.cast_abs, Int.cast_sum, Int.cast_mul, he] using h

end Lower

open Lower

theorem exists_witness :
    ∃ M : Matrix (Fin 16) (Fin 16) ℝ, (∀ i j, |M i j| ≤ 1) ∧
      ∀ x : Fin 16 → ℝ, (∀ j, x j = 1 ∨ x j = -1) →
        ∃ i, 7 ≤ |∑ j, M i j * x j| :=
  ⟨witness, witness_entries, lower_bound⟩

end Spencer16
