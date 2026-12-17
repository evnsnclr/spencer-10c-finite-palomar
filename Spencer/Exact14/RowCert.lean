module

public import Spencer.Exact14.BitRow

@[expose] public section

/-!
# A 32-leaf certificate for real rows in order 14

Each pattern is indexed by the bit mask of its negative positions.
The two children of a branch correspond to weight above six and at
most six. The kernel checks all leaves simultaneously using bit sets.
-/
namespace Spencer.Exact14
open Suffix

namespace RowCert

def z56 : Row := ![1,1,1,-1,-1,-1,1,1,1,1,1,1,1,1]
def z57 : Row := ![-1,1,1,-1,-1,-1,1,1,1,1,1,1,1,1]
def z88 : Row := ![1,1,1,-1,-1,1,-1,1,1,1,1,1,1,1]
def z99 : Row := ![-1,-1,1,1,1,-1,-1,1,1,1,1,1,1,1]
def z101 : Row := ![-1,1,-1,1,1,-1,-1,1,1,1,1,1,1,1]
def z104 : Row := ![1,1,1,-1,1,-1,-1,1,1,1,1,1,1,1]
def z105 : Row := ![-1,1,1,-1,1,-1,-1,1,1,1,1,1,1,1]
def z112 : Row := ![1,1,1,1,-1,-1,-1,1,1,1,1,1,1,1]
def z153 : Row := ![-1,1,1,-1,-1,1,1,-1,1,1,1,1,1,1]
def z163 : Row := ![-1,-1,1,1,1,-1,1,-1,1,1,1,1,1,1]
def z164 : Row := ![1,1,-1,1,1,-1,1,-1,1,1,1,1,1,1]
def z165 : Row := ![-1,1,-1,1,1,-1,1,-1,1,1,1,1,1,1]
def z169 : Row := ![-1,1,1,-1,1,-1,1,-1,1,1,1,1,1,1]
def z195 : Row := ![-1,-1,1,1,1,1,-1,-1,1,1,1,1,1,1]
def z196 : Row := ![1,1,-1,1,1,1,-1,-1,1,1,1,1,1,1]
def z197 : Row := ![-1,1,-1,1,1,1,-1,-1,1,1,1,1,1,1]
def z200 : Row := ![1,1,1,-1,1,1,-1,-1,1,1,1,1,1,1]
def z201 : Row := ![-1,1,1,-1,1,1,-1,-1,1,1,1,1,1,1]
def z208 : Row := ![1,1,1,1,-1,1,-1,-1,1,1,1,1,1,1]
def z209 : Row := ![-1,1,1,1,-1,1,-1,-1,1,1,1,1,1,1]
def z224 : Row := ![1,1,1,1,1,-1,-1,-1,1,1,1,1,1,1]

def t11 : Tree := .branch z197 (.leaf .T) (.leaf .R)
def t12 : Tree := .branch z197 (.leaf .R) (.leaf .R)
def t10 : Tree := .branch z200 t11 t12
def t9 : Tree := .branch z201 (.leaf .C) t10
def t8 : Tree := .branch z112 (.leaf .C) t9
def t7 : Tree := .branch z195 t8 (.leaf .R)
def t6 : Tree := .branch z208 (.leaf .C) t7
def t5 : Tree := .branch z209 (.leaf .C) t6
def t4 : Tree := .branch z196 t5 (.leaf .R)
def t19 : Tree := .branch z99 (.leaf .T) (.leaf .R)
def t18 : Tree := .branch z224 (.leaf .T) t19
def t17 : Tree := .branch z163 (.leaf .T) t18
def t24 : Tree := .branch z101 (.leaf .T) (.leaf .R)
def t23 : Tree := .branch z112 (.leaf .T) t24
def t22 : Tree := .branch z200 t23 (.leaf .R)
def t21 : Tree := .branch z165 (.leaf .T) t22
def t20 : Tree := .branch z195 t21 (.leaf .R)
def t16 : Tree := .branch z208 t17 t20
def t25 : Tree := .branch z197 (.leaf .R) (.leaf .R)
def t15 : Tree := .branch z104 t16 t25
def t14 : Tree := .branch z105 (.leaf .T) t15
def t13 : Tree := .branch z196 t14 (.leaf .R)
def t3 : Tree := .branch z169 t4 t13
def t2 : Tree := .branch z164 t3 (.leaf .R)
def t28 : Tree := .branch z104 (.leaf .T) (.leaf .T)
def t27 : Tree := .branch z196 t28 (.leaf .R)
def t31 : Tree := .branch z57 (.leaf .R) (.leaf .T)
def t30 : Tree := .branch z56 t31 (.leaf .L)
def t29 : Tree := .branch z197 t30 (.leaf .R)
def t26 : Tree := .branch z88 t27 t29
def t1 : Tree := .branch z153 t2 t26

set_option maxHeartbeats 4000000 in
lemma checked : t1.Checks (high 6) := by
  apply Tree.verify_ok _ _ _ (Bits.hi_zero 14)
  decide +kernel

end RowCert

theorem sorted {w : Fin 14 → ℝ} (hw : Sorted w) :
    ∃ k : Kind, 2 * k.loss w ≤ k.extra :=
  result_of_tree RowCert.t1 RowCert.checked hw

end Spencer.Exact14
