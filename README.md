# Strong EFX (EFX₀) allocations with at most four relevant goods per agent

[![verify](https://github.com/evanlin23/efx0-four-goods-proof/actions/workflows/verify.yml/badge.svg)](https://github.com/evanlin23/efx0-four-goods-proof/actions/workflows/verify.yml)
[![Lean](https://github.com/evanlin23/efx0-four-goods-proof/actions/workflows/lean.yml/badge.svg)](https://github.com/evanlin23/efx0-four-goods-proof/actions/workflows/lean.yml)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

**Theorem.** Every instance with at least one agent and nonnegative additive valuations, in which each agent positively values at most four
goods, has a complete EFX₀ allocation.

EFX₀, also called strong EFX, is envy-freeness up to any good in its all-goods form. It asks for v_i(X_i) ≥ v_i(X_j ∖ {h}) for all agents i ≠ j and
every good h ∈ X_j, including goods that i values at 0.

The theorem says that such an allocation exists. The proof is an algorithm that works in rounds. For natural-number values, `lean_rounds/` proves in Lean that after a reduction step the
algorithm needs at most (15n+1)·n(n+1)/2 rounds for n ≥ 1 agents, if every round makes a climbing improvement, which is the kind the proof makes. Lean does not bound the time of a round
or of the reduction. The paper states a bound on the time too, but that bound rests on a written analysis that one AI-assisted referee checked. It is not formalized and not included here.
Nothing here is about agents who value five or more goods.

There are two proofs of it here, a written one and one in Lean 4. They are closely related but not the same step by step.
The Lean proof is checked by Lean's kernel and covers values that are natural numbers. The written proof was read by AI-assisted referees. There was no human referee, and it is not peer reviewed.

## Contents

| Path | What |
|---|---|
| `proof/ALGO_TARGET4.md` | **The written proof.** Sections 1 to 8 are the proof, about 11,900 words, and can be read alone. |
| `lean/` | **The Lean 4 proof** of the theorem for values that are natural numbers. |
| `lean_rounds/` | A copy of `lean/` with two more theorems, which bound the number of rounds. [`lean_rounds/ROUNDS.md`](lean_rounds/ROUNDS.md) states them and what they do not cover. |
| `tests/` | A program that runs the written proof as an algorithm and checks every step, twelve broken controls, and a brute-force check of the theorem. |
| `referee/` | The reports of the referees, three on the written proof and one on the paper, with a table in `referee/README.md`. |
| `paper/main.pdf` | **The paper** (12 pages of body, with the full proof in the appendices). |
| `paper/` | LaTeX sources, bibliography, and `examples/check_examples.py`, which recomputes the examples and numbers of the paper. |

## How to check it

1. **Lean** (needs [elan](https://github.com/leanprover/elan), the toolchain is pinned in `lean/lean-toolchain`)

       cd lean
       lake exe cache get
       lake build
       ./check.sh

   The script compares the definitions and the statement with their frozen versions, builds the project, refuses `sorry` and the usual ways around the kernel, prints
   the axioms, and replays the 60 modules of the project with Lean's kernel. The last line has to be `OK`. [`lean/README.md`](lean/README.md) says what each step shows and what it does not show.

   For the bound on the number of rounds, run the same in `lean_rounds/` with `./check_rounds.sh` in place of `./check.sh`. It also checks that the
   frozen files are the same as in `lean/`, and it prints the axioms of `EFX.target4_rounds` and `EFX.target4_rounds_cubic`.

2. **Tests** (g++ with C++17 and Python 3.8 or later, no packages)

       python3 tests/check_all.py

   About three minutes on 2 cores. The exit status is 0 if and only if every check passes and every broken control is caught (output in `tests/check_output.txt`).

3. **Written proof.** Read Sections 1 to 8 of `proof/ALGO_TARGET4.md`. The end of its Section 10 names the places where an error is most likely.

4. **Paper** (TeX Live, the packages are listed in `paper/README.md`)

       cd paper
       pdflatex main && bibtex main && pdflatex main && pdflatex main

   Its script needs only Python 3, takes about two minutes, and has exit status 0 if and only if every check passes (output in `paper/examples/check_output.txt`).

       python3 paper/examples/check_examples.py

## What you have to trust

To believe the theorem for natural-number values, read the definitions in `lean/Lean4k/Model.lean` (about 50 lines with an instance, an allocation
as an owner map, EFX₀, and the number of relevant goods) and the statement in `lean/Lean4k/Statement.lean`.

    theorem EFX.target4 (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) : ∃ X : I.Alloc, I.EFX0 X

The rest is checked by Lean's kernel. The theorem uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`.
Without the option `--fresh`, `check.sh` takes the compiled Mathlib that it downloads as given.

Rational values reduce to natural numbers by scaling the values of each agent. This step is not in Lean, and neither is the case of real values. The written proof covers all nonnegative real values directly.

## Status of the review

- **Machine-checked** in Lean is the theorem for natural-number values. **Lean does not check the written proof line by line.** It proves the same theorem by a closely related proof.
  Some definitions differ, and the last part of the argument is organised differently. [`lean/PAPER_MAP.md`](lean/PAPER_MAP.md) maps each part of the written proof to Lean, and [`lean/DEVIATIONS.md`](lean/DEVIATIONS.md) lists the differences.
  Lean proves that an allocation exists. It does not check the algorithm of the written proof.
- **Read by referees.** The written proof was checked by several AI-assisted referee reads, with programs and by hand. **There was no human referee, and the proof is not peer reviewed.** Four referees read it. Two of them used their own program, and two read it by hand, one of these as part of refereeing the paper.
  [`referee/README.md`](referee/README.md) has the verdicts, the fixes and where they are in the text.
- **Tested** with a program that follows the cases of the written proof and checks each step with exact integers. In the runs listed in [`tests/TESTS.md`](tests/TESTS.md) there was no failure. All twelve broken controls failed, as they should.

The limits are the following.

- **The last changes had less review than the rest.** The reads with a program are of earlier versions. Version 7b4637e6c is the last one that was read in full, by the referee of the paper, by hand. The changes from it to version 93542a607 concern reasons and wording. In one place a hypothesis is worded differently, (E4) of Lemma 3.1. Another referee checked these changes line by line, by hand, and gave the verdict PASS. After that one more sentence was corrected, in the proof of 7.1, as the referee of the paper had suggested. That referee checked the new sentence in the text and in the paper.
- **An error was found on the way.** Lemma 6.4 was false as it was first stated. The proof used it only where it holds, and the lemma now has the missing condition. The author's tests had missed it. Later reads found several places with a wrong or missing reason, and these are corrected too.
- **The test program and the written proof have the same author.** A misreading that they share would not show. The programs of two referees were written from the text alone. They are not included here, and their counts are in the reports.
- **One step was never seen in a test run.** It is case 2 of Section 7 after the second try in case 6. Two referees checked it by hand.
- **Random instances say little about Section 7**, since they almost never reach its rare cases. The evidence from tests for these cases comes from planted and mutated states, which resemble each other.
- **Not checked by anybody** are the remark on polynomial running time in Section 8 and the simplifications in Section 11 as changes to the text. Neither is part of the proof.
- **The paper had a copy edit after its referee read it.** It changed wording only. All theorems, lemmas, definitions and formulas are the same, with one exception. The text on the running time in Section 5.3, Remark G.1 and Table 3 was rewritten to state the bounds on rounds and time with their conditions. The referee of the paper did not read the rewritten text.

## Earlier work

An extended abstract by Viswanathan and Mehta (AAMAS 2024) announced the corresponding statement for the weaker notion EFX, with a proof sketch.
In their definition only goods that the envious agent values positively are removed. A literature search up to 23 December 2026 did not find the EFX₀ statement elsewhere.
The search can have missed relevant papers. Google Scholar and some conference programs could not be reached, nor could DBLP in the last pass. In that pass new arXiv papers were judged by title and abstract.

## Provenance

This repository was extracted from a private research workspace. The written proof is from commit `fcdf14d3d888eb423469d3c64ec02e6b5a676519` and the Lean proof from commit `a2f346b0d19f7e4663d608a44dd7225ba4f8cb34` of that workspace.
`lean_rounds/` is from commit `313ab1c11a415d457136fdb49ddf1e2426931ee1`, with its notes changed to name files of this repository.
Notes and reports still name branches, commits and paths of the workspace, which cannot be opened from here. The text called `FULL_TARGET4.md` there is an earlier and longer proof. It is not included.
The result for at most three relevant goods, with its Lean formalization, is in [evanlin23/efx0-three-goods-proof](https://github.com/evanlin23/efx0-three-goods-proof).
The proofs, the code, the Lean formalization and the reports were developed with the assistance of AI coding agents.

`lean/Lean4k/Model.lean` comes from [evanlin23/mrd-efx](https://github.com/evanlin23/mrd-efx) (see `NOTICE`).

## License and citation

The Lean formalization, code, data and notes are licensed under Apache-2.0 (see `LICENSE` and `NOTICE`). The paper in
`paper/` is not covered by that license, and all rights to it are reserved, except for two third-party LaTeX files that are named in `NOTICE`. Citation metadata for the formalization and
code is in `CITATION.cff`.
