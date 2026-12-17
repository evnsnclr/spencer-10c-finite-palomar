module

public import Spencer.Exact14.Angular00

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

theorem check_CCL_0 : run .C .C .L (body .C .C .L 9 1 1 0 3 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCL_1 : run .C .C .L (body .C .C .L 10 1 0 0 2 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCL_2 : run .C .C .L (body .C .C .L 10 0 1 0 2 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCL_3 : run .C .C .L (body .C .C .L 11 0 0 0 1 1 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCL_4 : run .C .C .L (body .C .C .L 10 0 0 1 3 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCL_5 : run .C .C .L (body .C .C .L 11 0 0 0 2 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_CCL : Case .C .C .L := by
  apply case_of_list
    [(9,1,1,0,3,0,0,0),
      (10,1,0,0,2,0,1,0),
      (10,0,1,0,2,1,0,0),
      (11,0,0,0,1,1,1,0),
      (10,0,0,1,3,0,0,0),
      (11,0,0,0,2,0,0,1)]
  · rfl
  · refine cons_valid check_CCL_0 ?_
    refine cons_valid check_CCL_1 ?_
    refine cons_valid check_CCL_2 ?_
    refine cons_valid check_CCL_3 ?_
    refine cons_valid check_CCL_4 ?_
    refine cons_valid check_CCL_5 ?_
    simp


theorem check_LLC_0 : run .L .L .C (body .L .L .C 7 3 3 0 1 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_1 : run .L .L .C (body .L .L .C 8 3 2 0 0 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_2 : run .L .L .C (body .L .L .C 8 2 3 0 0 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_3 : run .L .L .C (body .L .L .C 8 2 2 1 1 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_4 : run .L .L .C (body .L .L .C 9 2 1 1 0 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_5 : run .L .L .C (body .L .L .C 9 1 2 1 0 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_6 : run .L .L .C (body .L .L .C 9 1 1 2 1 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_7 : run .L .L .C (body .L .L .C 10 1 0 2 0 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_8 : run .L .L .C (body .L .L .C 10 0 1 2 0 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_9 : run .L .L .C (body .L .L .C 10 0 0 3 1 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_10 : run .L .L .C (body .L .L .C 9 2 2 0 0 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_11 : run .L .L .C (body .L .L .C 10 1 1 1 0 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLC_12 : run .L .L .C (body .L .L .C 11 0 0 2 0 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_LLC : Case .L .L .C := by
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
  · refine cons_valid check_LLC_0 ?_
    refine cons_valid check_LLC_1 ?_
    refine cons_valid check_LLC_2 ?_
    refine cons_valid check_LLC_3 ?_
    refine cons_valid check_LLC_4 ?_
    refine cons_valid check_LLC_5 ?_
    refine cons_valid check_LLC_6 ?_
    refine cons_valid check_LLC_7 ?_
    refine cons_valid check_LLC_8 ?_
    refine cons_valid check_LLC_9 ?_
    refine cons_valid check_LLC_10 ?_
    refine cons_valid check_LLC_11 ?_
    refine cons_valid check_LLC_12 ?_
    simp


theorem check_LLL_0 : run .L .L .L (body .L .L .L 5 3 3 0 3 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_1 : run .L .L .L (body .L .L .L 6 3 2 0 2 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_2 : run .L .L .L (body .L .L .L 7 3 1 0 1 0 2 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_3 : run .L .L .L (body .L .L .L 8 3 0 0 0 0 3 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_4 : run .L .L .L (body .L .L .L 6 2 3 0 2 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_5 : run .L .L .L (body .L .L .L 7 2 2 0 1 1 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_6 : run .L .L .L (body .L .L .L 8 2 1 0 0 1 2 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_7 : run .L .L .L (body .L .L .L 7 1 3 0 1 2 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_8 : run .L .L .L (body .L .L .L 8 1 2 0 0 2 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_9 : run .L .L .L (body .L .L .L 8 0 3 0 0 3 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_10 : run .L .L .L (body .L .L .L 6 2 2 1 3 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_11 : run .L .L .L (body .L .L .L 7 2 1 1 2 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_12 : run .L .L .L (body .L .L .L 8 2 0 1 1 0 2 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_13 : run .L .L .L (body .L .L .L 7 1 2 1 2 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_14 : run .L .L .L (body .L .L .L 8 1 1 1 1 1 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_15 : run .L .L .L (body .L .L .L 9 1 0 1 0 1 2 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_16 : run .L .L .L (body .L .L .L 8 0 2 1 1 2 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_17 : run .L .L .L (body .L .L .L 9 0 1 1 0 2 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_18 : run .L .L .L (body .L .L .L 7 1 1 2 3 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_19 : run .L .L .L (body .L .L .L 8 1 0 2 2 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_20 : run .L .L .L (body .L .L .L 8 0 1 2 2 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_21 : run .L .L .L (body .L .L .L 9 0 0 2 1 1 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_22 : run .L .L .L (body .L .L .L 8 0 0 3 3 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_23 : run .L .L .L (body .L .L .L 7 2 2 0 2 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_24 : run .L .L .L (body .L .L .L 8 2 1 0 1 0 1 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_25 : run .L .L .L (body .L .L .L 9 2 0 0 0 0 2 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_26 : run .L .L .L (body .L .L .L 8 1 2 0 1 1 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_27 : run .L .L .L (body .L .L .L 9 1 1 0 0 1 1 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_28 : run .L .L .L (body .L .L .L 9 0 2 0 0 2 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_29 : run .L .L .L (body .L .L .L 8 1 1 1 2 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_30 : run .L .L .L (body .L .L .L 9 1 0 1 1 0 1 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_31 : run .L .L .L (body .L .L .L 9 0 1 1 1 1 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_32 : run .L .L .L (body .L .L .L 10 0 0 1 0 1 1 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_33 : run .L .L .L (body .L .L .L 9 0 0 2 2 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_34 : run .L .L .L (body .L .L .L 9 1 1 0 1 0 0 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_35 : run .L .L .L (body .L .L .L 10 1 0 0 0 0 1 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_36 : run .L .L .L (body .L .L .L 10 0 1 0 0 1 0 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_37 : run .L .L .L (body .L .L .L 10 0 0 1 1 0 0 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLL_38 : run .L .L .L (body .L .L .L 11 0 0 0 0 0 0 3) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_LLL : Case .L .L .L := by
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
  · refine cons_valid check_LLL_0 ?_
    refine cons_valid check_LLL_1 ?_
    refine cons_valid check_LLL_2 ?_
    refine cons_valid check_LLL_3 ?_
    refine cons_valid check_LLL_4 ?_
    refine cons_valid check_LLL_5 ?_
    refine cons_valid check_LLL_6 ?_
    refine cons_valid check_LLL_7 ?_
    refine cons_valid check_LLL_8 ?_
    refine cons_valid check_LLL_9 ?_
    refine cons_valid check_LLL_10 ?_
    refine cons_valid check_LLL_11 ?_
    refine cons_valid check_LLL_12 ?_
    refine cons_valid check_LLL_13 ?_
    refine cons_valid check_LLL_14 ?_
    refine cons_valid check_LLL_15 ?_
    refine cons_valid check_LLL_16 ?_
    refine cons_valid check_LLL_17 ?_
    refine cons_valid check_LLL_18 ?_
    refine cons_valid check_LLL_19 ?_
    refine cons_valid check_LLL_20 ?_
    refine cons_valid check_LLL_21 ?_
    refine cons_valid check_LLL_22 ?_
    refine cons_valid check_LLL_23 ?_
    refine cons_valid check_LLL_24 ?_
    refine cons_valid check_LLL_25 ?_
    refine cons_valid check_LLL_26 ?_
    refine cons_valid check_LLL_27 ?_
    refine cons_valid check_LLL_28 ?_
    refine cons_valid check_LLL_29 ?_
    refine cons_valid check_LLL_30 ?_
    refine cons_valid check_LLL_31 ?_
    refine cons_valid check_LLL_32 ?_
    refine cons_valid check_LLL_33 ?_
    refine cons_valid check_LLL_34 ?_
    refine cons_valid check_LLL_35 ?_
    refine cons_valid check_LLL_36 ?_
    refine cons_valid check_LLL_37 ?_
    refine cons_valid check_LLL_38 ?_
    simp


theorem check_CCT_0 : run .C .C .T (body .C .C .T 9 1 1 0 3 0 0 0) = true := by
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

theorem check_CCT_1 : run .C .C .T (body .C .C .T 10 1 0 0 2 0 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCT_2 : run .C .C .T (body .C .C .T 10 0 1 0 2 1 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCT_3 : run .C .C .T (body .C .C .T 11 0 0 0 1 1 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCT_4 : run .C .C .T (body .C .C .T 10 0 0 1 3 0 0 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCT_5 : run .C .C .T (body .C .C .T 11 0 0 0 2 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_CCT : Case .C .C .T := by
  apply case_of_list
    [(9,1,1,0,3,0,0,0),
      (10,1,0,0,2,0,1,0),
      (10,0,1,0,2,1,0,0),
      (11,0,0,0,1,1,1,0),
      (10,0,0,1,3,0,0,0),
      (11,0,0,0,2,0,0,1)]
  · rfl
  · refine cons_valid check_CCT_0 ?_
    refine cons_valid check_CCT_1 ?_
    refine cons_valid check_CCT_2 ?_
    refine cons_valid check_CCT_3 ?_
    refine cons_valid check_CCT_4 ?_
    refine cons_valid check_CCT_5 ?_
    simp


theorem check_CCR_0 : run .C .C .R (body .C .C .R 0 0 0 0 12 1 1 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CCR_1 : run .C .C .R (body .C .C .R 0 0 0 0 13 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_CCR : Case .C .C .R := by
  apply case_of_list
    [(0,0,0,0,12,1,1,0),
      (0,0,0,0,13,0,0,1)]
  · rfl
  · refine cons_valid check_CCR_0 ?_
    refine cons_valid check_CCR_1 ?_
    simp


theorem check_CTR_0 : run .C .T .R (body .C .T .R 0 0 0 0 10 1 3 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CTR_1 : run .C .T .R (body .C .T .R 0 0 0 0 11 0 2 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_CTR : Case .C .T .R := by
  apply case_of_list
    [(0,0,0,0,10,1,3,0),
      (0,0,0,0,11,0,2,1)]
  · rfl
  · refine cons_valid check_CTR_0 ?_
    refine cons_valid check_CTR_1 ?_
    simp


theorem check_CLR_0 : run .C .L .R (body .C .L .R 0 0 0 0 10 1 3 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CLR_1 : run .C .L .R (body .C .L .R 0 0 0 0 11 0 2 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_CLR : Case .C .L .R := by
  apply case_of_list
    [(0,0,0,0,10,1,3,0),
      (0,0,0,0,11,0,2,1)]
  · rfl
  · refine cons_valid check_CLR_0 ?_
    refine cons_valid check_CLR_1 ?_
    simp


theorem check_TLR_0 : run .T .L .R (body .T .L .R 0 0 0 0 8 3 3 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TLR_1 : run .T .L .R (body .T .L .R 0 0 0 0 9 2 2 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TLR_2 : run .T .L .R (body .T .L .R 0 0 0 0 10 1 1 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TLR_3 : run .T .L .R (body .T .L .R 0 0 0 0 11 0 0 3) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_TLR : Case .T .L .R := by
  apply case_of_list
    [(0,0,0,0,8,3,3,0),
      (0,0,0,0,9,2,2,1),
      (0,0,0,0,10,1,1,2),
      (0,0,0,0,11,0,0,3)]
  · rfl
  · refine cons_valid check_TLR_0 ?_
    refine cons_valid check_TLR_1 ?_
    refine cons_valid check_TLR_2 ?_
    refine cons_valid check_TLR_3 ?_
    simp


theorem check_TTR_0 : run .T .T .R (body .T .T .R 0 0 0 0 8 3 3 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TTR_1 : run .T .T .R (body .T .T .R 0 0 0 0 9 2 2 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TTR_2 : run .T .T .R (body .T .T .R 0 0 0 0 10 1 1 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_TTR_3 : run .T .T .R (body .T .T .R 0 0 0 0 11 0 0 3) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_TTR : Case .T .T .R := by
  apply case_of_list
    [(0,0,0,0,8,3,3,0),
      (0,0,0,0,9,2,2,1),
      (0,0,0,0,10,1,1,2),
      (0,0,0,0,11,0,0,3)]
  · rfl
  · refine cons_valid check_TTR_0 ?_
    refine cons_valid check_TTR_1 ?_
    refine cons_valid check_TTR_2 ?_
    refine cons_valid check_TTR_3 ?_
    simp


theorem check_LLR_0 : run .L .L .R (body .L .L .R 0 0 0 0 8 3 3 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLR_1 : run .L .L .R (body .L .L .R 0 0 0 0 9 2 2 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLR_2 : run .L .L .R (body .L .L .R 0 0 0 0 10 1 1 2) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_LLR_3 : run .L .L .R (body .L .L .R 0 0 0 0 11 0 0 3) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_LLR : Case .L .L .R := by
  apply case_of_list
    [(0,0,0,0,8,3,3,0),
      (0,0,0,0,9,2,2,1),
      (0,0,0,0,10,1,1,2),
      (0,0,0,0,11,0,0,3)]
  · rfl
  · refine cons_valid check_LLR_0 ?_
    refine cons_valid check_LLR_1 ?_
    refine cons_valid check_LLR_2 ?_
    refine cons_valid check_LLR_3 ?_
    simp


theorem check_RRC_0 : run .R .R .C (body .R .R .C 0 0 0 13 0 0 0 1) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_RRC : Case .R .R .C := by
  apply case_of_list
    [(0,0,0,13,0,0,0,1)]
  · rfl
  · refine cons_valid check_RRC_0 ?_
    simp


theorem check_RRT_0 : run .R .R .T (body .R .R .T 0 0 0 11 0 0 0 3) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_RRT : Case .R .R .T := by
  apply case_of_list
    [(0,0,0,11,0,0,0,3)]
  · rfl
  · refine cons_valid check_RRT_0 ?_
    simp


theorem check_RRL_0 : run .R .R .L (body .R .R .L 0 0 0 11 0 0 0 3) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_RRL : Case .R .R .L := by
  apply case_of_list
    [(0,0,0,11,0,0,0,3)]
  · rfl
  · refine cons_valid check_RRL_0 ?_
    simp


theorem check_RRR_0 : run .R .R .R (body .R .R .R 0 0 0 0 0 0 0 14) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem case_RRR : Case .R .R .R := by
  apply case_of_list
    [(0,0,0,0,0,0,0,14)]
  · rfl
  · refine cons_valid check_RRR_0 ?_
    simp


theorem check_CTL_0 : run .C .T .L (body .C .T .L 7 1 3 0 3 0 0 0) = true := by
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

theorem check_CTL_1 : run .C .T .L (body .C .T .L 8 1 2 0 2 0 1 0) = true := by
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

theorem check_CTL_2 : run .C .T .L (body .C .T .L 9 1 1 0 1 0 2 0) = true := by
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

theorem check_CTL_3 : run .C .T .L (body .C .T .L 10 1 0 0 0 0 3 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CTL_4 : run .C .T .L (body .C .T .L 8 0 3 0 2 1 0 0) = true := by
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

theorem check_CTL_5 : run .C .T .L (body .C .T .L 9 0 2 0 1 1 1 0) = true := by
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

theorem check_CTL_6 : run .C .T .L (body .C .T .L 10 0 1 0 0 1 2 0) = true := by
  apply start_ok
  as_aux_lemma => decide +kernel

theorem check_CTL_7 : run .C .T .L (body .C .T .L 8 0 2 1 3 0 0 0) = true := by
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
end Spencer.Exact14.Angle
