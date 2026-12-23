# Tests

`code/algo.cpp` runs the proof as an algorithm, in the case order of the text. The runs below were made for the release text (commit 93542a60). The program is the same as at 94cadc18. All values are integers, all sets are 64-bit masks. Every round is checked against the definitions:
* the new state has disjoint admissible bases, (V1)–(V3) hold, it is regular;
* C′ is a commit system (costs disjoint and in J, each T_u a claim);
* the key is strictly larger;
* the final split is EFX₀ by the raw definition, goods of value zero included.

**New since the first version: hypotheses of the lemmas are asserted** (`HYP=1`, the default without `BROKEN`).
* 3.1: (E1) to (E5) for every exchange, and (S1) or (S2) wherever the text claims one of them.
* 4.1: chain and path agents get pairs, none loses φ, and those that should rise do.
* Section 5: a commit is an arc, regions are disjoint, held bundles strictly contain no edge, 5.1, and 5.2 (no agent is landed on twice, and the landing meets the zone).
* Sections 6 and 7: no agent occurs twice on a leg, (I) at every step, legs of the path have no common agent, ℓ ∉ C in case 6, the form of T for |D| = 2, and the movers in 7.1.

All choices (scale φ, order of loading, arcs, paths, nodes, first main) are random. About half the time the arc is any arc of the definition. Planted states also get random old commits. The rounds also run on states that are far from optimal.

Build: `g++ -O2 -march=native -w -o algo algo.cpp`. Logs in `code/out/`. Runs are limited by time, so counts depend on the machine.

| run | command | instances | failures |
|---|---|---|---|
| random, n 3–10 | `algo gen 1 3 10 7 50 334` | 2,460,293 | 0 |
| hard instances of `H3/data` (all `.txt` files but the three below), ties broken in 110 random ways | `algo file 110 331` | 448,915 | 0 |
| `H3/data/thmX/omv.txt` | `algo file 5 332` | 362,880 | 0 |
| `H3/data/thmX/plant.txt`, `plant3.txt` | `algo file 25 333` | 175,000 | 0 |
| planted states and mutations, with old commits | `algo fuzz 2..5 55 3901..3904` | 2,139,052 | 0 |
| end to end: ties, zero goods, any agents with ≤ 4 goods, reduction of 1.1; checked with the original values | `algo full 3,5,7,9 30 391..394` | 38,953,207 | 0 |
| the referee's state for 6.4 (F1), 1000 random runs | `algo f1` | 1,000 | 0 |

215 perturbed instances of `H3/data` were skipped, because an agent was not critical. Most end-to-end instances are easy: the reduction or the first rounds solve them.

**How often the rare cases occurred** (first rounds of the fuzz runs):

| case | count |
|---|---|
| path with ≥ 2 / ≥ 3 / ≥ 4 legs | 766,558 / 182,522 / 12,901 |
| cost given to a released agent of S / soft agent | 77,872 / 82,240 |
| two goods in the cost, one held in the zone | 20,115 |
| two goods in the cost, new arc: then case 4 / 5 / 6 | 2,479 / 1,733 / 10,551 |
| cycle with a cheap leg / with a cheap closing leg | 213,989 / 15,463 |
| exchange with two or more fallers | 28,599 |
| exchange with a faller and a new base of three goods | 134,599 |
| states with a loaded old commit | 385,722 |
| exchange of 7.1 with Φ, Σ equal and C ≠ ∅ | 7,759 |

Over all rounds of the fuzz runs: case 3 (7.3) 44,244 times, 6.3 (h1) as whole leg / cycle / inner cycle 139,484 / 51,225 / 2,519, 6.4 with b in the pile / held 66,596 / 31,698.
In the random runs these cases almost never occur. So the zeros of the random runs say little about Section 7; the fuzz runs do.

**Controls.** Compile with `-DBROKEN=k`; the command is `algo fuzz 3 22 11` (55 seconds for k = 6). The new assertions are off in the controls, so a failure is a wrong state, a wrong split, a smaller key, or a step that cannot be carried out.

| k | what is broken | instances | failures |
|---|---|---|---|
| 1 | case 3 is left out | 301,295 | 84 |
| 2 | D_ℓ is not returned to the pile when ℓ is released | 214,714 | 2,174 |
| 3 | soft agents do not shield themselves | 212,067 | 26,339 |
| 4 | no test for b ∈ D_ℓ before a release | 310,047 | 3,540 |
| 5 | the closing leg is full although its last giver is released | 273,923 | 62 |
| 6 | the good g₁ is held without the test in case 6 | 519,051 | 3 |
| 7 | direct legs are full | 253,190 | 1,465 |
| 8 | a leg alone ignores that it returns to itself | 259,297 | 1,054 |
| 9 | 6.4 without the condition ℓ ∉ C (as it was first stated) | 273,177 | 939 |
| 10 | T need not be a claim, that is, (E3) is dropped | 253,379 | 381 |
| 11 | a landing with K_j ⊆ Y is kept and not used at once | 163,510 | 16,950 |
| 12 | soft agents are not loaded before the path | 344,365 | 57,201 |

With `-DBROKEN=9`, `algo f1` fails in 1,000 of 1,000 runs: the commit is destroyed. Control 6 is weak, with 3 failures, all of them wrong splits. In controls 3, 11 and 12 most failures are steps that cannot be carried out, not wrong final states.

**Errors in the test program itself.** The first run of this program version (before 94cadc18) had failures, all from two mistakes in the harness: states were not tested for validity before use, and (I) was tested before the new main was marked as being on the path. Both were corrected before the runs above.

**Not exercised.** Cases 1, 2 and 3 after a replacement in case 6 did not occur. Case 1 cannot occur there, because the cost has at most one good and T has two. Case 3 cannot either, because a root arc with three goods and at most one cost good contains B_e, and then case 2 applies. For case 2 the argument is the same as on the first try.

**Limits.** The program and the text have the same author, so a common misreading would not be seen. Two referees wrote their own programs (branches `efx-k4-ref-simplify2` and `efx-k4-ref-s2final`), which are independent of this one. A test cannot show that the text argues correctly for a step that works. n is at most 14 in the mutations (up to 20 in planted states) and 10 in the random runs. The n = 6 certification instances were not run. The simplifications in Section 11 of the text were not tested.
