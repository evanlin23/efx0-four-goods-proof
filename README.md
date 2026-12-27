# Strong EFX (EFX₀) allocations with at most four relevant goods per agent

**Theorem.** Every instance with at least one agent and nonnegative additive valuations, in which each agent positively values at most four
goods, has a complete EFX₀ allocation.

EFX₀, also called strong EFX, is envy-freeness up to any good in its all-goods form. It asks for v_i(X_i) ≥ v_i(X_j ∖ {h}) for all agents i ≠ j and
every good h ∈ X_j, including goods that i values at 0.

There is one proof, in the paper and in Lean 4. The paper has the whole proof in its body, and the Lean files follow it section by section.
Lean proves the theorem for real values, and for values in any linearly ordered cancellative commutative monoid.
The proof improves a partial allocation step by step. Lean also proves that in every reduced instance with n agents each sequence of
improvements has fewer than (15n+1)(n+1)n steps. Reduced instances have natural-number values, and every instance with natural-number values leads to one
with at most as many agents. The bound counts improvements. It does not bound the time of one improvement or of the reduction.

The case of five relevant goods is open.

## Contents

| Path | What |
|---|---|
| `paper/main.pdf` | **The paper** (27 pages in LLNCS format, with the proof in Sections 2 to 7 on pages 3 to 23). |
| `paper/` | LaTeX sources and bibliography. `paper/IDEAS.md` has one possible simplification that is not made in the text. |
| `lean/` | **The Lean 4 proof.** One directory for each section of the paper. [`lean/README.md`](lean/README.md) describes the files and the check, and [`lean/DEVIATIONS.md`](lean/DEVIATIONS.md) the differences in form from the paper. |
| `BLUEPRINT.md` | The Lean declarations and files of every definition, lemma, proposition and theorem of the paper. |
| `blueprint.py` | Writes `BLUEPRINT.md` from the paper and checks that all names exist in Lean and that no section cites a Lean directory of a later section. |

The comments in `lean/` cite `simple.tex`, the earlier text from which the paper was made. It is not in this repository. The numbers of all sections and statements are
the same in both, except that Proposition 7.4 is new. Theorem 7.5 of the paper is Remark (1) there. The conditions of Definition 6.2 have other labels in the paper (number 12 of `lean/DEVIATIONS.md`).

## How to check it

1. **Lean** (needs `curl` and `unzip`, and downloads Lean 4.34.0 and a part of the compiled Mathlib)

       cd lean
       ./setup.sh
       export PATH=/opt/lean/lean-4.34.0-linux/bin:$PATH    # if setup.sh installed Lean
       ./check.sh

   The script compares the definitions and statements with their frozen versions, builds the project from nothing, and refuses `sorry` and the usual ways
   around the kernel. It then has the kernel rebuild every constant from an empty environment and checks there that the five theorems have the statements
   in `lean/Spec.lean` (written without the proof files in scope) and use only the three standard axioms. It runs twenty-one controls that have to be
   rejected, and replays all modules of the project with Lean's kernel. It does not protect against a copy whose build runs code that writes other files
   or starts other programs. [`lean/README.md`](lean/README.md) says what the check shows and what it does not.
   The last line has to be `OK`.

2. **Names** (Python 3, no packages)

       python3 blueprint.py --check

3. **Paper** (TeX Live with pdflatex and bibtex)

       cd paper
       pdflatex main && bibtex main && pdflatex main && pdflatex main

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
- a formal version of every definition and lemma in Sections 2 to 7 of the paper.

**Lean does not check**

- that the text of the paper says the same as the formal statements. The names are compared by a script, the meaning has to be read,
- the running time. There is no bound on the time of a reduction step or of one improvement, and the paper claims none,
- the bound on the number of improvements for real values. For real values Lean proves existence,
- the examples, the related work, the remarks on open problems, and the remark at the end of Section 7 on instances without mild agents.

**Review**

- Two AI referees read `simple.tex` independently of each other. Both passed it with fixes of the wording, and neither found a gap. A third AI reader
  checked the changes made after these reports and passed them with four more fixes of the wording, which were made.
- The paper takes over the statements and proofs of that text. The abstract, the introduction, the short overviews at the beginning of Sections 5 to 7, the example in
  Section 3, the written-out proof of Lemma 3.7, the explanations around Definition 4.3 and after Definition 6.2, Theorem 7.5 (which spells out Remark (1)),
  Figure 1, Section 8 and the appendices are new in the paper. A further AI referee read them and compared the rest with that text. It passed the paper with fixes.
- The fixes and five of the six simplifications of that report were applied. They change the text, including the statements of Lemma 6.5(a) and
  Definition 6.2, and add Proposition 7.4. A further AI reader checked the applied changes and passed them.
- An AI audit of the Lean proof found it sound. That audit and three later adversarial ones found ways to make `check.sh` pass a copy that does not
  prove the theorem. They used the quoting of module names, a root module that was not replayed, a package override, two theorems with one name, a
  module outside the library, a definition put in place of a recursor, and wrong cached data that code run during the build writes into a compiled file.
  Each was closed and is now a control that `check.sh` has to reject. What `check.sh` does not guarantee is listed in [`lean/README.md`](lean/README.md).
- **No human has refereed the proof, and the paper is not peer reviewed.**

## Earlier work

An extended abstract by Viswanathan and Mehta (AAMAS 2024) announced the corresponding statement for the weaker notion EFX, with a proof sketch.
In their definition only goods that the envious agent values positively are removed (checked in the open-access text). A literature search up to 23 December 2026 did not find the EFX₀ statement elsewhere.
The search can have missed relevant papers. Google Scholar and some conference programs could not be reached.
Two preprints of December 2026 that the paper cites by DOI were seen only through their metadata.

## Provenance

The result for at most three relevant goods, with its Lean formalization, is in [evanlin23/efx0-three-goods-proof](https://github.com/evanlin23/efx0-three-goods-proof).
The proofs, the code, the Lean formalization and the paper were developed with the assistance of AI coding agents.

`lean/Lean4k/Model.lean` comes from [evanlin23/mrd-efx](https://github.com/evanlin23/mrd-efx) (see [`NOTICE`](NOTICE)).

## License

See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE). The Lean formalization, code and
notes are licensed under Apache-2.0. The paper in `paper/` is not covered by that license, and all rights to it are reserved, except for the two
third-party LaTeX files `llncs.cls` and `splncs04.bst`.
