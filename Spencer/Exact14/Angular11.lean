module

public import Spencer.Exact14.Angular10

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

theorem check_TTL_31 : run .T .T .L (body .T .T .L 9 0 1 1 1 1 0 1) = true := by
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

theorem check_TTL_32 : run .T .T .L (body .T .T .L 10 0 0 1 0 1 1 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TTL_33 : run .T .T .L (body .T .T .L 9 0 0 2 2 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TTL_34 : run .T .T .L (body .T .T .L 9 1 1 0 1 0 0 2) = true := by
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

theorem check_TTL_35 : run .T .T .L (body .T .T .L 10 1 0 0 0 0 1 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TTL_36 : run .T .T .L (body .T .T .L 10 0 1 0 0 1 0 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TTL_37 : run .T .T .L (body .T .T .L 10 0 0 1 1 0 0 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TTL_38 : run .T .T .L (body .T .T .L 11 0 0 0 0 0 0 3) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_TTL : Case .T .T .L := by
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
  · refine cons_valid check_TTL_0 ?_
    refine cons_valid check_TTL_1 ?_
    refine cons_valid check_TTL_2 ?_
    refine cons_valid check_TTL_3 ?_
    refine cons_valid check_TTL_4 ?_
    refine cons_valid check_TTL_5 ?_
    refine cons_valid check_TTL_6 ?_
    refine cons_valid check_TTL_7 ?_
    refine cons_valid check_TTL_8 ?_
    refine cons_valid check_TTL_9 ?_
    refine cons_valid check_TTL_10 ?_
    refine cons_valid check_TTL_11 ?_
    refine cons_valid check_TTL_12 ?_
    refine cons_valid check_TTL_13 ?_
    refine cons_valid check_TTL_14 ?_
    refine cons_valid check_TTL_15 ?_
    refine cons_valid check_TTL_16 ?_
    refine cons_valid check_TTL_17 ?_
    refine cons_valid check_TTL_18 ?_
    refine cons_valid check_TTL_19 ?_
    refine cons_valid check_TTL_20 ?_
    refine cons_valid check_TTL_21 ?_
    refine cons_valid check_TTL_22 ?_
    refine cons_valid check_TTL_23 ?_
    refine cons_valid check_TTL_24 ?_
    refine cons_valid check_TTL_25 ?_
    refine cons_valid check_TTL_26 ?_
    refine cons_valid check_TTL_27 ?_
    refine cons_valid check_TTL_28 ?_
    refine cons_valid check_TTL_29 ?_
    refine cons_valid check_TTL_30 ?_
    refine cons_valid check_TTL_31 ?_
    refine cons_valid check_TTL_32 ?_
    refine cons_valid check_TTL_33 ?_
    refine cons_valid check_TTL_34 ?_
    refine cons_valid check_TTL_35 ?_
    refine cons_valid check_TTL_36 ?_
    refine cons_valid check_TTL_37 ?_
    refine cons_valid check_TTL_38 ?_
    simp


theorem check_TTT_0 : run .T .T .T (body .T .T .T 5 3 3 0 3 0 0 0) = true := by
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
        · apply State.join
          · as_aux_lemma => decide +kernel
          · apply State.join
            · apply State.join
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
              · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
            · as_aux_lemma => decide +kernel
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
      · apply State.join
        · as_aux_lemma => decide +kernel
        · apply State.join
          · as_aux_lemma => decide +kernel
          · as_aux_lemma => decide +kernel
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
        · apply State.join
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
end Spencer.Exact14.Angle
