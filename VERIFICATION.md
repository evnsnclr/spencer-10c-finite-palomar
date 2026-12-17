# Verification status

The Lean 4.33.1 sources this package is converted from built and reported
standard axioms only for the three theorems (receipts in the research
repository). All mathematical review so far is by AI agents.

## Runs on Lean 4.35.0 (17 December 2026, a university cluster)

All at commit 1740c3d, same input hash.

| Check | Result |
| --- | --- |
| Clean build from nothing | passed, 1,743 Lake jobs, 43 minutes on 12 cores |
| Exact literal types, `Solution` imported alone | passed for all three theorems |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` only, for all three |
| `leanchecker` replay | 93 of 93 modules |
| `lake comparator` | con-ron accepted 16,612 declarations, NanoDa accepts, Lean default kernel accepts, "Your solution is okay!" |

Three earlier Comparator runs were cancelled by the scheduler after all three
kernels had accepted and are not counted. This is a local run of Comparator,
not a Palomar registration.

The commits after 1740c3d change only `README.md`, `NOTICE`,
`VERIFICATION.md` and `formalization.yaml`. No Lean file, `lakefile.toml`,
`lake-manifest.json`, `lean-toolchain`, `comparator.json` or script differs
from 1740c3d, so the checked content is the same, but the hash of the whole
tree is not.

A repeat of the full job (clean build, inspection, Comparator) on the tree of
commit 1a7e3a0 ran as job 17277918 and gave **no verdict**. con-ron accepted
16,612 declarations, NanoDa accepted and the Lean default kernel accepted, but
the scheduler preempted the job at 1 h 43 m, its node-local temporary files
vanished, and Comparator exited with status 1 ("no such file or directory")
without printing its final line. This is the same failure as the three
uncounted runs above. So the only Comparator pass is on commit 1740c3d; there
is none on a later tree. Commits after 1a7e3a0 differ from it only in
`formalization.yaml` and this file.

This public repository is a single commit made from that final tree. It
differs from it in two ways only: the first lines of `README.md`, and the
omission of the cluster job script used for the runs above, which carried
account details. No Lean or build file differs.
