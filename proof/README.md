# The written proof

`ALGO_TARGET4.md` is the proof, and `CHANGES.md` explains the tags in it, such as [R1] or [H-D6]. Both are unchanged copies from commit fcdf14d3d of the private workspace.
Sections 1 to 8 are the proof. Sections 9 to 11 are remarks, and nothing in the proof depends on them.

The two files name other files by their place in the workspace.

| Named there | Here |
|---|---|
| `code/algo.cpp`, `code/out/` | [`../tests/code/`](../tests/code/) |
| `TESTS.md` | [`../tests/TESTS.md`](../tests/TESTS.md) |
| the branch `efx-k4-lean`, `lean4k/DEVIATIONS.md` | [`../lean/`](../lean/README.md), [`../lean/DEVIATIONS.md`](../lean/DEVIATIONS.md) |
| the branches `efx-k4-ref-simplify2`, `efx-k4-ref-s2final`, `efx-k4-ref-s2final-hand`, `efx-k4-ref-paper` | [`../referee/`](../referee/README.md) |
| `FULL_TARGET4.md`, `STATUS.md`, `H3/data` | not included. The first is an earlier and longer proof of the same theorem. The definitions and facts that Sections 1 to 3 reuse from it are proved in the text |

The changes up to version 93542a607 were checked in [`DIFF_CHECK_FINAL.md`](../referee/S2HAND/DIFF_CHECK_FINAL.md). One sentence in the proof of 7.1 was changed after that, with the tag P-F4. The suggestion for it is note b in [`DIFF_CHECK.md`](../referee/PAPER/DIFF_CHECK.md).
