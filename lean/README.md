# The Lean proof

Lean 4.34.0 with Mathlib. `./setup.sh` fetches the part of the Mathlib cache that is used, and `./check.sh` checks everything (`JOBS=4 ./check.sh` uses four
processes for the replay). The last line has to be `OK`.

| Files in `Lean4k/` | Section of the paper |
|---|---|
| `Model.lean`, `Statement.lean` (frozen) | 1, the model and `EFX.target4` for natural-number values |
| `ModelReal.lean`, `StatementReal.lean` (frozen) | 1, the model and `EFX.target4_ordered`, `EFX.target4_real` for ordered types and real values |
| `Reduction/{Core,Critical,Values}.lean` | 2, reduced instances, the reduction, real values |
| `States/{Basic,Sets,Edges,Scale,Regular}.lean` | 3, all definitions about states, edges, the scale, regular states, chains |
| `Exchanges/{Exchange,Frozen,Pairs}.lean` | 4, the exchange lemma, frozen agents, pair holders and zones |
| `Arcs/{Giving,Placement,Run,Commits}.lean` | 5, giving, the placement lemma, runs, commits |
| `Loading/{Load,Hold}.lean` | 6, loadings and walks, held goods |
| `Path/{Walks,Claims,Finish}.lean` | 7, where walks end, claims on a lazy agent, the end of the proof |
| `Algorithm/{Key,Rounds}.lean`, `Main.lean`, `StatementRounds.lean` | 8, the bound on the number of improvements for every reduced instance (`EFX.target4_rounds`), the reduction (`EFX.target4_reduction`), and the main theorem |

[`../BLUEPRINT.md`](../BLUEPRINT.md) lists the declarations for every statement of the paper.

## What the check shows

1. The statements, the files with their definitions, and the files that the script trusts are the frozen ones (`FROZEN.sha256`). The script itself and
   `FROZEN.sha256` are not protected, so read them.
2. Everything is built, no source file has `sorry`, an own axiom, or one of the usual ways around the kernel. No source file outside the frozen ones
   declares an instance, an attribute (other than `ext`) or notation.
3. The five theorems have the printed statements and depend only on `propext`, `Classical.choice` and `Quot.sound`. The script writes these queries itself.
   No module of the project declares an axiom, by a search of the compiled files.
4. Each of the five theorems has the statement in the frozen file [`Spec.lean`](Spec.lean), which imports only Mathlib and frozen definition files. So
   nothing in a proof file can change what the statement means.
5. Seven controls fail as they should. They are a changed definition, a theorem from a new axiom, a forged line on the axioms, a hidden axiom, a proof
   that the kernel has not seen, and two instances that change what a numeral in a statement means.
6. `leanchecker` replays the compiled proofs of all modules of this project with the kernel, on top of the compiled Mathlib. `./replay.sh --fresh` replays
   Mathlib as well, which needs about 10 GB of memory.

It does not show that the definitions say what one wants. For this read `Model.lean`, `ModelReal.lean` and the statements in `Spec.lean`, and for the
bound on the number of improvements also the definitions in `Reduction/Core.lean` and `States/Basic.lean`.
