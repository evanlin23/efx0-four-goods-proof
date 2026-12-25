# Strong EFX (EFX₀) allocations with at most four relevant goods per agent

[![Lean](https://github.com/evanlin23/efx0-four-goods-proof/actions/workflows/lean.yml/badge.svg)](https://github.com/evanlin23/efx0-four-goods-proof/actions/workflows/lean.yml)
[![verify](https://github.com/evanlin23/efx0-four-goods-proof/actions/workflows/verify.yml/badge.svg)](https://github.com/evanlin23/efx0-four-goods-proof/actions/workflows/verify.yml)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)

**Theorem.** Every instance with at least one agent and nonnegative additive valuations, in which each agent positively values at most four
goods, has a complete EFX₀ allocation.

EFX₀, also called strong EFX, is envy-freeness up to any good in its all-goods form. It asks for v_i(X_i) ≥ v_i(X_j ∖ {h}) for all agents i ≠ j and
every good h ∈ X_j, including goods that i values at 0.

There is one proof, in the paper and in Lean 4. The paper has the whole proof in its body and follows the Lean files section by section and lemma by lemma.
Lean proves the theorem for real values, and for values in any linearly ordered cancellative commutative monoid.
The proof improves a partial allocation step by step. Lean also proves that in every reduced instance with n agents each sequence of
improvements has fewer than (15n+1)·n(n+1)/2 steps. Reduced instances have natural-number values, and every instance with natural-number values leads to one
with at most as many agents. The bound counts improvements. It does not bound the time of one improvement or of the reduction.

The case of five relevant goods is open.

## Contents

| Path | What |
|---|---|
| `paper/main.pdf` | **The paper** (38 pages in LLNCS format, with the proof in Sections 2 to 8). |
| `paper/` | LaTeX sources, bibliography, and `examples/check_examples.py`, which recomputes the numbers of the paper and tests the theorem. |
| `lean/` | **The Lean 4 proof.** One directory for each section of the paper. [`lean/README.md`](lean/README.md) describes the files and the check. |
| `BLUEPRINT.md` | The Lean declarations and files of every definition, lemma and theorem of the paper. |
| `blueprint.py` | Writes `BLUEPRINT.md` from the paper and checks that all names exist in Lean and that no section cites a Lean directory of a later section. |

## How to check it

1. **Lean** (needs [elan](https://github.com/leanprover/elan), the toolchain is pinned in `lean/lean-toolchain`)

       cd lean
       ./setup.sh
       ./check.sh

   The script compares the definitions and statements with their frozen versions, builds the project, refuses `sorry` and the usual ways around the kernel,
   prints the statements and axioms of the five main theorems, searches the compiled files for axioms, checks the five theorems against the statements in
   `lean/Spec.lean` (written without the proof files in scope), refuses instances, attributes and notation outside the frozen files, runs seven controls
   that have to fail, and replays all modules of the project with Lean's kernel.
   The last line has to be `OK`.

2. **Names** (Python 3, no packages)

       python3 blueprint.py --check

3. **Paper** (TeX Live with pdflatex and bibtex)

       cd paper
       pdflatex main && bibtex main && pdflatex main && pdflatex main

4. **Numbers and tests** (Python 3, no packages, about three minutes)

       python3 paper/examples/check_examples.py

   The exit status is 0 if and only if every check passes. The output of one run is in `paper/examples/check_output.txt`.

## What you have to trust

To believe the theorem for real values, read the definitions in `lean/Lean4k/ModelReal.lean` (instances, bundles, allocations as maps from goods to agents,
EFX₀, and the number of relevant goods) and the statement in `lean/Lean4k/StatementReal.lean`.

    theorem EFX.target4_real (I : EFX.RInst ℝ) (hn : 0 < I.n) (hv : ∀ i g, 0 ≤ I.v i g) (h : ∀ i, I.numRelevant i ≤ 4) :
        ∃ X : I.Alloc, I.EFX0 X

The version for natural numbers, `EFX.target4`, is in `Statement.lean` with the definitions in `Model.lean`. The rest is checked by Lean's kernel.
The theorems use only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The check takes the compiled Mathlib that `setup.sh`
downloads as given. `./replay.sh --fresh` replays Mathlib too.

## Status

**Lean checks**

- the existence theorem for natural-number, real and general ordered values (`EFX.target4`, `EFX.target4_real`, `EFX.target4_ordered`),
- the bound on the number of improvements, for every reduced instance (`EFX.target4_rounds`), and the reduction from an arbitrary instance with
  natural-number values, which removes nothing if all agents are critical (`EFX.target4_reduction`),
- a formal version of every definition and lemma in Sections 2 to 8 of the paper.

**Lean does not check**

- that the text of the paper says the same as the formal statements. The names are compared by a script, the meaning has to be read.
  AI agents compared the text with the Lean files, and the errors that they found were corrected. No human has made this comparison,
- the running time. There is no bound on the time of a reduction step or of one improvement, and the paper claims none,
- the bound on the number of improvements for real values. For real values Lean proves existence,
- the examples, the related work, the remarks on open problems, and the remark in Section 7 on instances without mild agents. The numbers of the examples are checked by the script.

**There was no human referee, and the paper is not peer reviewed.**

The script `check_examples.py` runs an algorithm that follows an earlier written version of the proof (`proof/ALGO_TARGET4.md` in release 1.0.0, commit 239fa1e).
It uses the same states, scale, exchanges and key as the paper but chooses the arcs in a different way. So it tests the theorem and the common definitions,
and it does not test the loadings in Sections 6 and 7 of the paper. Tests are not a proof.

## Earlier work

An extended abstract by Viswanathan and Mehta (AAMAS 2024) announced the corresponding statement for the weaker notion EFX, with a proof sketch.
In their definition only goods that the envious agent values positively are removed. A literature search up to 23 December 2026 did not find the EFX₀ statement elsewhere.
The search can have missed relevant papers. Google Scholar and some conference programs could not be reached.
Two preprints of December 2026 that the paper cites by DOI were seen only through their metadata.

## Provenance

This version replaces release 1.0.0 (commit 239fa1e), which had a written proof and a different Lean proof side by side, with a list of 15 differences.
The result for at most three relevant goods, with its Lean formalization, is in [evanlin23/efx0-three-goods-proof](https://github.com/evanlin23/efx0-three-goods-proof).
The proofs, the code, the Lean formalization and the paper were developed with the assistance of AI coding agents.

`lean/Lean4k/Model.lean` comes from [evanlin23/mrd-efx](https://github.com/evanlin23/mrd-efx) (see `NOTICE`).

## License and citation

The Lean formalization, code, data and notes are licensed under Apache-2.0 (see `LICENSE` and `NOTICE`). The paper in
`paper/` is not covered by that license, and all rights to it are reserved, except for two third-party LaTeX files that are named in `NOTICE`.
Citation metadata for the formalization and code is in `CITATION.cff`.
