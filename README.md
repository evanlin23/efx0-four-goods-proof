# Strong EFX (EFX₀) allocations with at most four relevant goods per agent

**Theorem.** Every instance with at least one agent and nonnegative additive valuations, in which each agent positively values at most four
goods, has a complete EFX₀ allocation.

EFX₀, also called strong EFX, is envy-freeness up to any good in its all-goods form. It asks for v_i(X_i) ≥ v_i(X_j ∖ {h}) for all agents i ≠ j and
every good h ∈ X_j, including goods that i values at 0.

There is one proof, in the paper and in Lean 4. The Lean files follow the paper section by section, and [`BLUEPRINT.md`](BLUEPRINT.md) lists the Lean
names of every statement. The proof improves a partial allocation step by step until the goods that are left can be handed out. It is an algorithm, and
both the number of improvements and the running time are bounded.

## What Lean proves

| Theorem | What it says |
|---|---|
| `EFX.target4` | The theorem for natural-number values. |
| `EFX.target4_real` | The theorem for nonnegative real values. |
| `EFX.target4_ordered` | The theorem for nonnegative values in any linearly ordered cancellative commutative monoid. |
| `EFX.target4_reduction` | Every instance with at least one agent, natural-number values and at most four relevant goods per agent leads to a reduced instance with at most as many agents. Every EFX₀ allocation of the reduced instance gives one of the instance. |
| `EFX.target4_rounds` | The bound on the number of improvements. |
| `EFX.target4_runtime` | The bound on the running time of a procedure that is written as a program (Corollary 8.2 of the paper). |

**`EFX.target4_rounds`** is about every reduced instance with n ≥ 1 agents. There is a valid state to start from. If a valid state cannot finish, then one of the
changes in Table 1 of the paper improves it. However the improvements are chosen, there are fewer than (6n+1)(n+1)n of them in a row. From every valid
state some improvements in a row lead to a state that can finish, and such a state gives an EFX₀ allocation. This theorem counts improvements. It does not bound the time of one improvement.

**`EFX.target4_runtime`** is about the program `EFX.K4.Run.solve`. For every instance with n ≥ 1 agents, m goods, natural-number values and at most four relevant
goods per agent, the program returns an EFX₀ allocation of all goods after at most

    10300000 ((n+1)⁸ + (n+1)⁵ (m+1))

elementary steps. The program makes the reduction and then goes through the phases of Algorithm 1 of the paper. In each round it tries candidates for the next
state, tests each of them from the definitions, and takes the first one that is an improvement.

Theorem 8.1 of the paper says that Algorithm 1 itself can be carried out in O(n⁵ + n³ m) steps. It is proved in the paper only, not in Lean.

## Contents

| Path | What |
|---|---|
| `paper/main.pdf` | **The paper.** The proof is in Sections 3 to 7, and the bounds are in Section 8. |
| `paper/` | LaTeX source and bibliography. |
| `lean/` | **The Lean 4 proof.** [`lean/README.md`](lean/README.md) describes the files and the check, and [`lean/DEVIATIONS.md`](lean/DEVIATIONS.md) the differences in form from the paper. |
| `BLUEPRINT.md` | The Lean declarations and files of every definition, lemma, proposition, theorem and corollary of the paper. |
| `blueprint.py` | Writes `BLUEPRINT.md` from the paper and checks that all names exist in Lean and that no section cites a Lean directory of a later section. |

## How to check it

1. **Lean** (needs `curl` and `unzip`, and downloads Lean 4.34.0 and a part of the compiled Mathlib)

       cd lean
       ./setup.sh
       export PATH=/opt/lean/lean-4.34.0-linux/bin:$PATH    # if setup.sh installed Lean
       ./check.sh

   The last line has to be `OK`. On 4 cores the check takes about 62 minutes, with a peak of 14.6 GB of memory.

   The script compares the definitions and statements with their frozen versions, builds the project from nothing, and refuses `sorry` and the usual ways
   around the kernel. It then has the kernel rebuild every constant from an empty environment and checks there that the six theorems have the statements
   in `lean/Spec.lean` (written without the proof files in scope) and use only the three standard axioms. It runs twenty-two controls that have to be
   rejected, and replays all modules of the project with Lean's kernel. It does not protect against a copy whose build runs code that writes other files
   or starts other programs. [`lean/README.md`](lean/README.md) says what the check shows and what it does not.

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

For `EFX.target4_rounds` and `EFX.target4_reduction`, read also `StatementRounds.lean` and the definitions in `Reduction/Core.lean`, `States/Basic.lean` and
`Key/Defs.lean`.

For `EFX.target4_runtime`, read also the program in `Run/Timed.lean`, `Run/Tests.lean`, `Run/Search.lean` and `Run/Solve.lean`. The step counts are
annotations in the text of this program: each group of operations is written with the number of steps that it costs. Lean adds these numbers up and proves the
bound for the sum. It does not check that a number is right for the operations next to it, so a reader has to read this. `Run/Timed.lean` says what
counts as one step.

The theorems use only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. The check takes the compiled Mathlib that `setup.sh`
downloads as given. `./replay.sh --fresh` replays Mathlib too.

Lean does not check

- that the text of the paper says the same as the formal statements. The names are compared by a script, and the meaning has to be read,
- Theorem 8.1 of the paper,
- the number of improvements and the running time for real values. For real values Lean proves existence,
- the examples and the related work in the paper.

The paper is not peer reviewed.

## License

See [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE), which also gives the origin of `lean/Lean4k/Model.lean`. The Lean formalization, code and
notes are licensed under Apache-2.0. The paper in `paper/` is not covered by that license, and all rights to it are reserved, except for the two
third-party LaTeX files `llncs.cls` and `splncs04.bst`.

The case of five relevant goods is open.
