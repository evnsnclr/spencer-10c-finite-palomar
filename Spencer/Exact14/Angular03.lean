module

public import Spencer.Exact14.Angular02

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

theorem check_LLT_29 : run .L .L .T (body .L .L .T 8 1 1 1 2 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_30 : run .L .L .T (body .L .L .T 9 1 0 1 1 0 1 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_31 : run .L .L .T (body .L .L .T 9 0 1 1 1 1 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_32 : run .L .L .T (body .L .L .T 10 0 0 1 0 1 1 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_33 : run .L .L .T (body .L .L .T 9 0 0 2 2 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_34 : run .L .L .T (body .L .L .T 9 1 1 0 1 0 0 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_35 : run .L .L .T (body .L .L .T 10 1 0 0 0 0 1 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_36 : run .L .L .T (body .L .L .T 10 0 1 0 0 1 0 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_37 : run .L .L .T (body .L .L .T 10 0 0 1 1 0 0 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLT_38 : run .L .L .T (body .L .L .T 11 0 0 0 0 0 0 3) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_LLT : Case .L .L .T := by
  apply case_of_list
    [(5,3,3,0,3,0,0,0),
      (6,3,2,0,2,0,1,0),
      (7,3,1,0,1,0,2,0),
      (8,3,0,0,0,0,3,0),
      (6,2,3,0,2,1,0,0),
      (7,2,2,0,1,1,1,0),
      (8,2,1,0,0,1,2,0),
      (7,1,3,0,1,2,0,0),
      (8,1,2,0,0,2,1,0),
      (8,0,3,0,0,3,0,0),
      (6,2,2,1,3,0,0,0),
      (7,2,1,1,2,0,1,0),
      (8,2,0,1,1,0,2,0),
      (7,1,2,1,2,1,0,0),
      (8,1,1,1,1,1,1,0),
      (9,1,0,1,0,1,2,0),
      (8,0,2,1,1,2,0,0),
      (9,0,1,1,0,2,1,0),
      (7,1,1,2,3,0,0,0),
      (8,1,0,2,2,0,1,0),
      (8,0,1,2,2,1,0,0),
      (9,0,0,2,1,1,1,0),
      (8,0,0,3,3,0,0,0),
      (7,2,2,0,2,0,0,1),
      (8,2,1,0,1,0,1,1),
      (9,2,0,0,0,0,2,1),
      (8,1,2,0,1,1,0,1),
      (9,1,1,0,0,1,1,1),
      (9,0,2,0,0,2,0,1),
      (8,1,1,1,2,0,0,1),
      (9,1,0,1,1,0,1,1),
      (9,0,1,1,1,1,0,1),
      (10,0,0,1,0,1,1,1),
      (9,0,0,2,2,0,0,1),
      (9,1,1,0,1,0,0,2),
      (10,1,0,0,0,0,1,2),
      (10,0,1,0,0,1,0,2),
      (10,0,0,1,1,0,0,2),
      (11,0,0,0,0,0,0,3)]
  · rfl
  · refine cons_valid check_LLT_0 ?_
    refine cons_valid check_LLT_1 ?_
    refine cons_valid check_LLT_2 ?_
    refine cons_valid check_LLT_3 ?_
    refine cons_valid check_LLT_4 ?_
    refine cons_valid check_LLT_5 ?_
    refine cons_valid check_LLT_6 ?_
    refine cons_valid check_LLT_7 ?_
    refine cons_valid check_LLT_8 ?_
    refine cons_valid check_LLT_9 ?_
    refine cons_valid check_LLT_10 ?_
    refine cons_valid check_LLT_11 ?_
    refine cons_valid check_LLT_12 ?_
    refine cons_valid check_LLT_13 ?_
    refine cons_valid check_LLT_14 ?_
    refine cons_valid check_LLT_15 ?_
    refine cons_valid check_LLT_16 ?_
    refine cons_valid check_LLT_17 ?_
    refine cons_valid check_LLT_18 ?_
    refine cons_valid check_LLT_19 ?_
    refine cons_valid check_LLT_20 ?_
    refine cons_valid check_LLT_21 ?_
    refine cons_valid check_LLT_22 ?_
    refine cons_valid check_LLT_23 ?_
    refine cons_valid check_LLT_24 ?_
    refine cons_valid check_LLT_25 ?_
    refine cons_valid check_LLT_26 ?_
    refine cons_valid check_LLT_27 ?_
    refine cons_valid check_LLT_28 ?_
    refine cons_valid check_LLT_29 ?_
    refine cons_valid check_LLT_30 ?_
    refine cons_valid check_LLT_31 ?_
    refine cons_valid check_LLT_32 ?_
    refine cons_valid check_LLT_33 ?_
    refine cons_valid check_LLT_34 ?_
    refine cons_valid check_LLT_35 ?_
    refine cons_valid check_LLT_36 ?_
    refine cons_valid check_LLT_37 ?_
    refine cons_valid check_LLT_38 ?_
    simp


theorem check_TTC_0 : run .T .T .C (body .T .T .C 7 3 3 0 1 0 0 0) = true := by
  apply start_ok
  apply State.join
  · apply State.join
    · apply State.join
      · apply State.join
        · apply State.join
          · apply State.join
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · apply State.join
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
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

theorem check_TTC_1 : run .T .T .C (body .T .T .C 8 3 2 0 0 0 1 0) = true := by
  apply start_ok
  apply State.join
  · apply State.join
    · apply State.join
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
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

theorem check_TTC_2 : run .T .T .C (body .T .T .C 8 2 3 0 0 1 0 0) = true := by
  apply start_ok
  apply State.join
  · apply State.join
    · apply State.join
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
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
end Spencer.Exact14.Angle
