module

public import Spencer.Exact14.Widths

@[expose] public section

/-!
Relative-sign enumeration. Rebuild this file with
`python3 private/n13/d14/generate.py`. Splits only limit memory.
The Lean kernel verifies each search, including coverage.
-/

namespace Spencer.Exact14.Angle
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

theorem check_CCC_0 : run .C .C .C (body .C .C .C 11 1 1 0 1 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCC_1 : run .C .C .C (body .C .C .C 12 1 0 0 0 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCC_2 : run .C .C .C (body .C .C .C 12 0 1 0 0 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCC_3 : run .C .C .C (body .C .C .C 12 0 0 1 1 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCC_4 : run .C .C .C (body .C .C .C 13 0 0 0 0 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_CCC : Case .C .C .C := by
  apply case_of_list
    [(11,1,1,0,1,0,0,0),
      (12,1,0,0,0,0,1,0),
      (12,0,1,0,0,1,0,0),
      (12,0,0,1,1,0,0,0),
      (13,0,0,0,0,0,0,1)]
  · rfl
  · refine cons_valid check_CCC_0 ?_
    refine cons_valid check_CCC_1 ?_
    refine cons_valid check_CCC_2 ?_
    refine cons_valid check_CCC_3 ?_
    refine cons_valid check_CCC_4 ?_
    simp

end Spencer.Exact14.Angle
