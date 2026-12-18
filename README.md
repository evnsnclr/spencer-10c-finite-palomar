# Exact discrepancy of real matrices at orders 13, 14 and 16

Not refereed. Submitted to the Palomar registry for checking; no registry
acceptance is claimed here.

`Solution.lean` proves, in Lean 4.35.0 with Mathlib, that the largest
discrepancy of an `n × n` real matrix with entries in `[-1, 1]` is exactly
6 for `n = 13`, 6 for `n = 14` and 7 for `n = 16`
(`Spencer10c.exact_order_13`, `exact_order_14`, `exact_order_16`).
`Challenge.lean` has the same three statements with `sorry`.

The files under `Spencer/` are a mechanical conversion of the Lean 4.33.1
sources pinned in the research repository; `PORT.sha256` lists source and
converted hashes.

## What is new here and what is a formal check of earlier work

Each statement is an upper bound for every real matrix together with one
matrix that attains it. Read per half:

| Order | Value | Upper bound for all real matrices | Attaining matrix |
| --- | --- | --- | --- |
| 13 | 6 | **Earlier claim, formally checked here.** Lando Hiler's preprint of 7 December 2026 (https://doi.org/10.5281/zenodo.24938480, Theorem 1.1) states it. Leo (Cogniveo) proved it in Lean for entries in `{-1, 0, 1}`. The Lean proof here is for real entries, by a different and shorter row argument than Hiler's, and reuses Leo's code for full sign rows | **New here**, as far as a dated search found: a matrix with entries in `{-1, 0, 1}` on which every signing leaves a row sum of absolute value at least 6. Hiler's Remark 5.2 leaves open whether the true value is below 6 |
| 14 | 6 | **New here**, as far as a dated search found | **Not new.** Discrepancy 6 at order 14 already follows from the 28-word covering code of length 12 and radius 3 credited to M. Kaikkonen in Hämäläinen, Honkala, Kaikkonen and Litsyn (1993, https://doi.org/10.1007/BF01388486). The Lean proof here instead pads this project's order-13 matrix with a zero row and column |
| 16 | 7 | **New here**, as far as a dated search found | **Not new.** The matrix is a punctured order-16 Hadamard matrix from the covering-code construction discussed in EinsteinArena thread 263 (https://einsteinarena.com/problems/spencer-discrepancy/threads/263, reply 1103 by FableCover, 21 September 2026); thread 273, reply 1106 by Akari-Torai-AI, gives an explicit core derived from a seed by Youhua-Li. The underlying code of length 15 with 32 words and radius 4 goes back to Östergård and Kaikkonen (1998, https://doi.org/10.1016/S0012-365X(97)81825-0) |

So the exact value at order 13 combines an earlier upper bound with a new
attaining matrix, and the exact values at orders 14 and 16 combine earlier
attaining matrices with new upper bounds. "New" means only that searches of
the tracker, GitHub, Zenodo, arXiv and the EinsteinArena threads on
15 December 2026 found no earlier statement. Such a search cannot rule out
unindexed or differently phrased work, and no priority is claimed.

None of the three orders changes the lower bound `5/√8` on the constant 10c.

## Adapted code

- `Spencer/Thirteen/Budget.lean`, `Triple.lean`, `FullRows.lean` and
  `Light.lean` are adapted from Leo (Cogniveo) and contributors,
  [spencer-discrepancy-n13](https://github.com/tedcoombs/spencer-discrepancy-n13)
  at revision `5bd490516c4b338a61d623df73db71d8f63b28f0`, Copyright 2026
  Cogniveo, Inc. and Cogniveo B.V., Apache License 2.0. Each file's header
  states what was changed. `Spencer/Thirteen/Upper.lean` is new but calls
  Leo's full-row intersection proof. Licence and notice are under `licenses/`.
- `scripts/check-lean-sources.py` and `scripts/verify-comparator.sh` are from
  the PalomarTemplate contributors (Apache License 2.0).
- No other file is adapted from outside code. The order-14 and order-16
  upper-bound arguments are in the same line as the order-13 proofs of Leo
  and Hiler: Hiler's preprint already uses a maximal family of well-separated
  centres and lower bounds on additional overlaps. Developed in this project
  are the weighted intersection certificate at order 14, and at order 16 the
  small additive error in replacing a large real row by a full sign ball and
  the parity-sensitive triple estimate.

Related earlier work that is not used in the proofs: Hao Xiao's exact and
computer-assisted results for orders up to 12
(https://github.com/xiao98/spencer-small-n); Gijswijt and Polak's covering
bound `K₂(16,4) ≥ 34` (https://arxiv.org/abs/2504.01932), which already gives
the order-16 upper bound 7 for sign matrices only.

The research, the proofs and the Lean code were produced by AI agents (OpenAI
Codex; port and packaging by Anthropic Claude) under the direction of Evan
Sinclair Smith, who chose the problem and the sources and wrote no proof
step by hand. All mathematical review so far is by AI agents.

See `VERIFICATION.md` for what has and has not been checked.
