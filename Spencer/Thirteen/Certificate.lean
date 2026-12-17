module

public import Spencer.Suffix

@[expose] public section

/-!
# The four suffix cases in dimension 13

These are integer computations over all 8192 sign vectors per test.
The values and the patterns are from the supplied finite proof.
-/

namespace Spencer.Thirteen
open Spencer.Suffix

def H₁ : Fin 13 → ℤ := ![1,-1,-1,-1,1,-1,1,1,1,1,1,1,1]
def H₂ : Fin 13 → ℤ := ![-1,-1,1,-1,1,-1,1,1,1,1,1,1,1]
def H₃ : Fin 13 → ℤ := ![-1,-1,-1,1,-1,1,1,1,1,1,1,1,1]
def H₄ : Fin 13 → ℤ := ![-1,-1,-1,-1,1,1,1,1,1,1,1,1,1]

def pass (x : List ℤ) (z : Fin 13 → ℤ) := high 0 (minus x (List.ofFn z))

def joint (x : List ℤ) (z : Fin 13 → ℤ) := high 12 (plus x (List.ofFn z))

def check₁ (x : List ℤ) := high 6 x && joint x H₁
def check₂ (x : List ℤ) := high 6 x && pass x H₁ && joint x H₂
def check₃ (x : List ℤ) := high 6 x && pass x H₁ && pass x H₂ && joint x H₃
def check₄ (x : List ℤ) := high 6 x && pass x H₁ && pass x H₂ && pass x H₃ && joint x H₄
def escapes (x : List ℤ) := high 6 x && pass x H₄ && decide (x.sum < 7)

set_option maxHeartbeats 6000000

theorem cert₁ : count check₁ 13 [] = 211 := by decide +kernel
theorem cert₂ : count check₂ 13 [] = 292 := by decide +kernel
theorem cert₃ : count check₃ 13 [] = 280 := by decide +kernel
theorem cert₄ : count check₄ 13 [] = 295 := by decide +kernel
theorem cert₀ : count escapes 13 [] = 0 := by decide +kernel

end Spencer.Thirteen
