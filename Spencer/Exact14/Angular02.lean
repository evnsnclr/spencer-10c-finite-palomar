module

public import Spencer.Exact14.Angular01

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

theorem check_CTL_8 : run .C .T .L (body .C .T .L 9 0 1 1 2 0 1 0) = true := by
  apply start_ok
  apply State.join
  · apply State.join
    · apply State.join
      · apply State.join
        · apply State.join
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

theorem check_CTL_9 : run .C .T .L (body .C .T .L 10 0 0 1 1 0 2 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CTL_10 : run .C .T .L (body .C .T .L 9 0 2 0 2 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CTL_11 : run .C .T .L (body .C .T .L 10 0 1 0 1 0 1 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CTL_12 : run .C .T .L (body .C .T .L 11 0 0 0 0 0 2 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_CTL : Case .C .T .L := by
  apply case_of_list
    [(7,1,3,0,3,0,0,0),
      (8,1,2,0,2,0,1,0),
      (9,1,1,0,1,0,2,0),
      (10,1,0,0,0,0,3,0),
      (8,0,3,0,2,1,0,0),
      (9,0,2,0,1,1,1,0),
      (10,0,1,0,0,1,2,0),
      (8,0,2,1,3,0,0,0),
      (9,0,1,1,2,0,1,0),
      (10,0,0,1,1,0,2,0),
      (9,0,2,0,2,0,0,1),
      (10,0,1,0,1,0,1,1),
      (11,0,0,0,0,0,2,1)]
  · rfl
  · refine cons_valid check_CTL_0 ?_
    refine cons_valid check_CTL_1 ?_
    refine cons_valid check_CTL_2 ?_
    refine cons_valid check_CTL_3 ?_
    refine cons_valid check_CTL_4 ?_
    refine cons_valid check_CTL_5 ?_
    refine cons_valid check_CTL_6 ?_
    refine cons_valid check_CTL_7 ?_
    refine cons_valid check_CTL_8 ?_
    refine cons_valid check_CTL_9 ?_
    refine cons_valid check_CTL_10 ?_
    refine cons_valid check_CTL_11 ?_
    refine cons_valid check_CTL_12 ?_
    simp


theorem check_LLT_0 : run .L .L .T (body .L .L .T 5 3 3 0 3 0 0 0) = true := by
  apply start_ok
  apply State.join
  · apply State.join
    · apply State.join
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

theorem check_LLT_1 : run .L .L .T (body .L .L .T 6 3 2 0 2 0 1 0) = true := by
  apply start_ok
  apply State.join
  · apply State.join
    · apply State.join
      · apply State.join
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

theorem check_LLT_2 : run .L .L .T (body .L .L .T 7 3 1 0 1 0 2 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_3 : run .L .L .T (body .L .L .T 8 3 0 0 0 0 3 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_4 : run .L .L .T (body .L .L .T 6 2 3 0 2 1 0 0) = true := by
  apply start_ok
  apply State.join
  · apply State.join
    · apply State.join
      · apply State.join
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

theorem check_LLT_5 : run .L .L .T (body .L .L .T 7 2 2 0 1 1 1 0) = true := by
  apply start_ok
  apply State.join
  · apply State.join
    · apply State.join
      · apply State.join
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
        · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

theorem check_LLT_6 : run .L .L .T (body .L .L .T 8 2 1 0 0 1 2 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_7 : run .L .L .T (body .L .L .T 7 1 3 0 1 2 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_8 : run .L .L .T (body .L .L .T 8 1 2 0 0 2 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_9 : run .L .L .T (body .L .L .T 8 0 3 0 0 3 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_10 : run .L .L .T (body .L .L .T 6 2 2 1 3 0 0 0) = true := by
  apply start_ok
  apply State.join
  · apply State.join
    · apply State.join
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
      · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

theorem check_LLT_11 : run .L .L .T (body .L .L .T 7 2 1 1 2 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_12 : run .L .L .T (body .L .L .T 8 2 0 1 1 0 2 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_13 : run .L .L .T (body .L .L .T 7 1 2 1 2 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_14 : run .L .L .T (body .L .L .T 8 1 1 1 1 1 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_15 : run .L .L .T (body .L .L .T 9 1 0 1 0 1 2 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_16 : run .L .L .T (body .L .L .T 8 0 2 1 1 2 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_17 : run .L .L .T (body .L .L .T 9 0 1 1 0 2 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_18 : run .L .L .T (body .L .L .T 7 1 1 2 3 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_19 : run .L .L .T (body .L .L .T 8 1 0 2 2 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_20 : run .L .L .T (body .L .L .T 8 0 1 2 2 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_21 : run .L .L .T (body .L .L .T 9 0 0 2 1 1 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_22 : run .L .L .T (body .L .L .T 8 0 0 3 3 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_23 : run .L .L .T (body .L .L .T 7 2 2 0 2 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_24 : run .L .L .T (body .L .L .T 8 2 1 0 1 0 1 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_25 : run .L .L .T (body .L .L .T 9 2 0 0 0 0 2 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_26 : run .L .L .T (body .L .L .T 8 1 2 0 1 1 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_27 : run .L .L .T (body .L .L .T 9 1 1 0 0 1 1 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_28 : run .L .L .T (body .L .L .T 9 0 2 0 0 2 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel
end Spencer.Exact14.Angle
