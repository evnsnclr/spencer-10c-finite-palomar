module

public import Spencer.Exact14.Angular04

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

theorem check_TTC_7 : run .T .T .C (body .T .T .C 10 1 0 2 0 0 1 0) = true := by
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

theorem check_TTC_8 : run .T .T .C (body .T .T .C 10 0 1 2 0 1 0 0) = true := by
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

theorem check_TTC_9 : run .T .T .C (body .T .T .C 10 0 0 3 1 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TTC_10 : run .T .T .C (body .T .T .C 9 2 2 0 0 0 0 1) = true := by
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

theorem check_TTC_11 : run .T .T .C (body .T .T .C 10 1 1 1 0 0 0 1) = true := by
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

theorem check_TTC_12 : run .T .T .C (body .T .T .C 11 0 0 2 0 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_TTC : Case .T .T .C := by
  apply case_of_list
    [(7,3,3,0,1,0,0,0),
      (8,3,2,0,0,0,1,0),
      (8,2,3,0,0,1,0,0),
      (8,2,2,1,1,0,0,0),
      (9,2,1,1,0,0,1,0),
      (9,1,2,1,0,1,0,0),
      (9,1,1,2,1,0,0,0),
      (10,1,0,2,0,0,1,0),
      (10,0,1,2,0,1,0,0),
      (10,0,0,3,1,0,0,0),
      (9,2,2,0,0,0,0,1),
      (10,1,1,1,0,0,0,1),
      (11,0,0,2,0,0,0,1)]
  · rfl
  · refine cons_valid check_TTC_0 ?_
    refine cons_valid check_TTC_1 ?_
    refine cons_valid check_TTC_2 ?_
    refine cons_valid check_TTC_3 ?_
    refine cons_valid check_TTC_4 ?_
    refine cons_valid check_TTC_5 ?_
    refine cons_valid check_TTC_6 ?_
    refine cons_valid check_TTC_7 ?_
    refine cons_valid check_TTC_8 ?_
    refine cons_valid check_TTC_9 ?_
    refine cons_valid check_TTC_10 ?_
    refine cons_valid check_TTC_11 ?_
    refine cons_valid check_TTC_12 ?_
    simp


theorem check_TTL_0 : run .T .T .L (body .T .T .L 5 3 3 0 3 0 0 0) = true := by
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
      · apply State.join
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

theorem check_TTL_1 : run .T .T .L (body .T .T .L 6 3 2 0 2 0 1 0) = true := by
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
end Spencer.Exact14.Angle
