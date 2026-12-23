# EFX₀ for additive agents who value at most four goods: Lean 4 formalization

```lean
theorem EFX.target4 (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) : ∃ X : I.Alloc, I.EFX0 X
```

A reader does not have to follow the proof to check the result. It is enough to read three short files and to run one script; see "How to check the result".

## What the statement says

Finitely many agents divide finitely many goods. Every agent has a value for every good, and the value of a set of goods is the sum of the values.
If there is at least one agent, and every agent gives a positive value to **at most four goods**, then all the goods can be handed out so that the
result is **EFX₀**: no agent i prefers the bundle of another agent j to its own once any single good is removed from the bundle of j. The removed
good may be one that i values at zero; this is what the index 0 stands for, and it is the strong form of the condition.

The definitions are in `Lean4k/Model.lean`:

| Lean | meaning |
|---|---|
| `Inst` | `n` agents, `m` goods, and the value `v i g`, a natural number, of good `g` for agent `i` |
| `I.Alloc` | an allocation: a map from goods to agents, so every good is given to exactly one agent |
| `I.bundleVal X i j ex` | the value for agent `i` of the bundle of agent `j`, without the good `ex` if one is given |
| `I.EFX0 X` | for all agents `i ≠ j` and every good `g` in the bundle of `j`: the bundle of `j` without `g` is worth at most as much to `i` as its own bundle |
| `numRelevant I i` | the number of goods with positive value for agent `i` |

- `0 < I.n` is needed: with goods but no agents there is no allocation.
- Values are natural numbers. Rational values reduce to this case, since each agent's values can be multiplied by a common denominator. This
  step is not part of the formalization.

## Build

With [elan](https://github.com/leanprover/elan), which installs the version of Lean in `lean-toolchain`:

```sh
lake exe cache get   # compiled Mathlib
lake build
```

Without elan, on x86-64 Linux, `./setup.sh` installs Lean 4.34.0 in `/opt/lean` (or in `$LEAN_DIR`) and fetches only the part of the Mathlib cache that is
needed. Then `export PATH=/opt/lean/lean-4.34.0-linux/bin:$PATH` and `lake build`.

## How to check the result

**1. Read** these three files. No other Lean file has to be read: the rest is proof, and Lean checks it.

| file | what to look for |
|---|---|
| `Lean4k/Model.lean` | the definitions in the table above, about 50 lines. Do they say what EFX₀ and "at most four goods" should mean? |
| `Lean4k/Statement.lean` | the theorem. Its proof is one line that refers to `Lean4k/Main.lean` |
| `Axioms.lean` | three lines that print the statement and the axioms used |

These files are **frozen**: they did not change while the proof was worked on. Their SHA-256 are

```
6fb23357317adca005b3814f865ebda06154b20953a3d1c10c6d07c859138559  Lean4k/Model.lean
1048188dcb3f5de5b05d13251d5364f82e9163288beeaa32ede3d1781a784a2e  Lean4k/Statement.lean
3ff54ea766a8285e337e9ec6e64f7523546651ab0918ef256fb620563829e92d  Axioms.lean
```

**2. Run**, after the build,

```sh
./check.sh           # the check
./check.sh --fresh   # the same, but the last step also replays Mathlib and Lean's library (about 12 minutes and 10 GB of memory)
```

The last line has to be `OK`; otherwise it is `FAILED: …` with the reason. The output also has to contain

```
'EFX.target4' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean and Mathlib.

**3. What each step shows**

| step of `check.sh` | what it shows | what it does not show |
|---|---|---|
| frozen files | the three files are the ones listed in `FROZEN.sha256` | that the definitions are the right ones. For this you have to read them |
| `lake build` | Lean accepts every proof | that nothing is left open: a proof with `sorry` gives only a warning, and an added axiom not even that |
| search for commands such as `axiom`, `native_decide`, `unsafe`, `macro`, `notation` | none of the usual ways around the kernel, or to change the meaning of the statement, is in the source files | it is only a text search, an extra precaution. The axiom line and the replay do not depend on it |
| `Axioms.lean` | the theorem as Lean reads it, and everything it assumes. An open proof anywhere below it would appear as `sorryAx`, `native_decide` or an added axiom under its own name | that the compiled files were made honestly; this is the next step |
| replay (`replay.sh`) | the kernel checks all compiled proofs of this project again. So no declaration got into the compiled files without passing the kernel | it accepts axioms and `sorry`, so it does not replace the step before. It takes the compiled Mathlib as given; `--fresh` does not |

The replay uses `leanchecker`, formerly the separate project `lean4checker`. It is part of the Lean toolchain, so it always has the right version.

**What is left to trust:** your reading of the two files with definitions and statement, the kernel of Lean, and, without `--fresh`, the compiled Mathlib that `lake exe cache get` downloads.
`leanchecker` uses the kernel of the same Lean version, so it is not an independent second implementation. That Lean's axioms are the right ones for mathematics is assumed, as usual.

While somebody works on the proof, `./check.sh --wip` allows `sorry` and counts it, and leaves out the replay. The GitHub Actions workflow
[`.github/workflows/lean.yml`](../.github/workflows/lean.yml) builds the project and runs `./check.sh`.

## Text and files

The Lean proof follows two texts. The first part follows Sections 1-7 of `FULL_TARGET4.md` (version a6920b9dd608c99fa754bd4f20579bbc1eb2dd4e), an earlier and longer proof that is not in this repository.
The last part, the path, follows Sections 5-8 of a shorter proof of the same theorem, `ALGO_TARGET4.md` (commit f719af9cd). The final version of that text is [`proof/ALGO_TARGET4.md`](../proof/ALGO_TARGET4.md).
Its changes since f719af9cd are listed in [`proof/CHANGES.md`](../proof/CHANGES.md). Paths, branches and commits in the documents of this folder are those of the private workspace, where this folder was called `lean4k`.

| file | content |
|---|---|
| `Lean4k/S1` … `Lean4k/S7` | the lemmas of `FULL_TARGET4.md` that are used, by section |
| `Lean4k/S8`, `Lean4k/Helpers` | the path, and helper lemmas |
| `BLUEPRINT.md` | for each numbered result the Lean name and the file, how the path is proved, and modelling decisions |
| `DEVIATIONS.md` | where the Lean proof differs from `ALGO_TARGET4.md` |
| `PAPER_MAP.md` | for each section of the written proof the Lean files and theorems, and the differences in short |
| `LEAN_ISSUES.md` | what was found in `FULL_TARGET4.md` and in the first Lean statements |

## Decisions

- **Mathlib is used** (v4.34.0, the version of the toolchain). The proof is about finite sets, sums, cardinalities and maxima over finitely many
  states, and Mathlib has all of this. `setup.sh` fetches only the
  part of the binary cache that is needed (about 3100 files). Mathlib adds no axioms besides the three standard ones.
- **The perturbation (Lemma 1.2) is done inside ℕ by scaling plus tie-breaking**, without a limit: the new value of a valued good g is
  N·v(g) + 2^(index of g), with N above all sums of the powers of two; worthless goods stay worthless. Subset sums become distinct since binary
  expansions are unique, criticality is kept, and w(S) ≥ w(T) implies v(S) ≥ v(T), so an EFX₀ allocation carries back directly.
  A lexicographic tie-break would have to be carried through every later inequality; the scaling is used only once.
- **Agents and goods are arbitrary finite types** in all files except `Model`, `Statement` and the end of `Main`, so that the deletions of Lemma 1.1 are an induction on the number of agents. `Main.lean` goes back to `Fin n`, `Fin m`.
- **Rank 3** is coded by d_i = c_i. Then {a,b,c,d} is the set of valued goods for every agent.
