# The Lean proof

Lean 4.34.0 with Mathlib. `./setup.sh` fetches the part of the Mathlib cache that is used, and `./check.sh` checks everything. The last line has to be `OK`.
On 4 cores with 16 GB the full check takes about 62 minutes, with a peak of 14.6 GB of memory (resident sizes summed over its processes).
[`judge.sh`](judge.sh) (point 6) takes 600 s and 5.6 GB when run by itself.
`JOBS=1 ./check.sh` uses less memory in the replay by module and is a little slower.

It is a formalization of the proof in the paper [`../paper/main.tex`](../paper/main.tex). The comments cite the numbers of its sections and statements, and the files follow the
paper section by section.

| Files in `Lean4k/` | Section of the paper |
|---|---|
| `Model.lean`, `Statement.lean` (frozen) | 1, the model and `EFX.target4` for natural-number values |
| `ModelReal.lean`, `StatementReal.lean` (frozen) | 1, the model and `EFX.target4_ordered`, `EFX.target4_real` for ordered types and real values |
| `Reduction/Core.lean`, `States/Basic.lean` (frozen) | 2, reduced instances; holdings, scores, claims, valid states, kinds of agents |
| `Reduction/{Values,Reduce}.lean` | 3, real values; Lemma 3.1 (reduction) |
| `Holdings/{Sets,Claims,Score}.lean` | 3, sets of relevant goods; Lemma 3.2 (claims) |
| `States/{Exist,Kinds}.lean` | 4, Lemma 4.1 (the start state, finishing); Lemma 4.2 (kinds of agents) |
| `Key/Defs.lean` (frozen) | 5, 6 and Table 1: trades, full systems, improvements |
| `Trades/{Change,Alone,Ring,Valid,Score}.lean` | 5, Lemma 5.1; Lemma 5.2; a trade from a list of agents; Lemma 5.4; Lemma 5.5 |
| `Loading/{Final,Walks,Defs,Trade,Landing,Pile,Full,Small}.lean` | 6, the choice of the state; walks; Definition 6.2; Lemma 6.3; Lemma 6.4; Lemma 6.5; Lemma 6.6 |
| `Remaining/{Keep,Spare,KeyGood}.lean` | 7, Lemma 7.1; Lemma 7.2; Lemma 7.3 |
| `Remaining/{Offer,Release,Step}.lean` | 7, Proposition 7.4: Steps 1 and 2; the released agent; Steps 3 and 4 |
| `Remaining/Finish.lean`, `Main.lean` | 7, the proof of Theorem 1.1 |
| `Key/{Measure,Count}.lean`, `StatementRounds.lean` (the last is frozen) | 8, fewer than `(6n+1)(n+1)n` improvements for every reduced instance (`EFX.target4_rounds`), and the reduction (`EFX.target4_reduction`) |
| `Run/{Timed,Tests,Search,Solve}.lean`, `StatementRuntime.lean` (frozen) | 8, the cost model, the procedure of Corollary 8.2 as a program (`solve`), and `EFX.target4_runtime` (Corollary 8.2) |
| `Run/{Values,TestsOk,RingsOk,OffersOk,SmallOk,BigOk,StartOk,SolveOk}.lean` | 8, the program finds an EFX₀ allocation |
| `Run/{Cost,CostSearch,CostSolve}.lean` | 8, the number of its steps |

## The algorithm

`EFX.K4.Run.solve` is the procedure of Corollary 8.2, written as a program. It takes an instance with natural-number values and returns an allocation and the
number of elementary steps. It first makes the reduction of Lemma 3.1 and takes the start state. Then it goes through the phases of Algorithm 1 in rounds.
In each round it tries candidates for the next state: every set of relevant goods for one agent alone, every ring along the pointers, and one more full agent. It takes the
first candidate that is a valid state with a full system and a larger measure, and it tests this from the definitions. `EFX.target4_runtime` says that the
allocation is EFX₀ and that there are at most `10300000 ((n+1)⁸ + (n+1)⁵ (m+1))` steps for `n` agents and `m` goods.
Theorem 8.1 of the paper, with `O(n⁵ + n³ m)` steps, is about Algorithm 1 itself and is proved in the paper only (points 16 to 20 of
[`DEVIATIONS.md`](DEVIATIONS.md)). The program can be run, for example with

```lean
import Lean4k
def I : EFX.Inst := ⟨3, 6, fun i g => (([[5,4,3,2,0,0], [5,4,3,0,0,1], [0,5,4,3,2,0]] : List (List ℕ)).getD i.1 []).getD g.1 0⟩
def main : IO Unit := do
  let r := EFX.K4.Run.solve I (by decide)
  IO.println s!"{(List.finRange I.m).map fun g => (r.val.fn g).val}, {r.steps} steps"
```

in a file `Try.lean` and `lake env lean --run Try.lean`. The interpreter needs some seconds for this.

[`../BLUEPRINT.md`](../BLUEPRINT.md) lists the declarations for every statement of the paper, and [`DEVIATIONS.md`](DEVIATIONS.md)
the differences from the paper.

## What the check shows

If `./check.sh` ends in `OK`, then, under the conditions below:

1. The tree has no `lakefile.lean`, no symbolic link and no `package-overrides.json` (in any spelling of capitals), any of which can make `lake` build other sources than the ones that are
   hashed and searched. `.lake/packages` (the downloads) is not looked into.
2. The statements, the files with their definitions, and the files that the script trusts are the frozen ones (`FROZEN.sha256`).
3. `.lake/build` is deleted and everything is built from the sources. Compiled files that were there before are not used. Every source file is built, and none contains `sorry` or one of the words that `check.sh` lists. A word is found wherever it stands, also inside a longer one, since
   Lean reads `0run_elab` as the numeral 0 and the command `run_elab`; so `unsafeCast` or `builtin_initialize` is found too. The exceptions are `axioms`
   (as in `#print axioms`), `axiom.` at the end of a sentence and `elabo…` (as in "elaboration"). This is a search for words, a second guard and not a proof
   that there is no other way; what decides is points 6 and 8. The words are those for an own axiom or a way around the kernel, and words that changing an environment from inside a file
   uses and that no source file here has: `partial`, `run_cmd`, `run_meta`, `run_elab`, `run_tac`, `by_elab`, `addDecl`, `addDeclCore`,
   `addAndCompile`, `Environment`, `getEnv`, `setEnv`, `modifyEnv`, `doCheck`, `Declaration`, `Elab`, `import Lean`, `priority`,
   `default_instance`, among others (the list is `hatch` in `check.sh`). Not in the list, since the source files use them: `instance`, `OfNat` and `set_option`. So an instance at the default priority, which is enough to
   change what a numeral means, passes the search.
   No name of a file or directory under `Lean4k` has a character outside
   `A-Za-z0-9_.-`.
4. Every module name that the imports lead to from `Lean4k` has parts made only of letters, digits, `_` and `'`. The frozen program
   [`Names.lean`](Names.lean) reads this from the compiled files right after the build, before anything of the project is compiled or run again, and
   the script stops if it fails. A name such as `Lean4k.«..».Evil` makes `lake` build a file outside the library, which the searches of point 3 and the
   replay by module do not look at, and can give a module the name `Lean`, which `Verify.lean` imports. `Names.lean` is run by plain `lean`, not
   `lake env lean`, with `LEAN_PATH` unset, in a new directory that holds only it and `lean-toolchain`, so its own `import Lean` is the toolchain's.
5. Each of the six theorems has the statement in the frozen file [`Spec.lean`](Spec.lean), which imports only Mathlib and frozen definition files, and it
   depends on no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. No module of the project declares an axiom. The frozen program
   [`Verify.lean`](Verify.lean) checks this in the compiled environment with the kernel. It reads the compiled files as they are, and by itself
   it is not enough (point 6). It loads no instance, elaborator, macro or notation of the project,
   so an instance or a macro in a proof file cannot change what is compared. A proof file may declare these.
6. The frozen program [`Judge.lean`](Judge.lean), run by [`judge.sh`](judge.sh), loads `Spec` and `Lean4k` as `Verify.lean` does
   and has the kernel replay every constant of that environment, those of Mathlib and Lean included, from an empty environment, with the code of
   `leanchecker --fresh`.
   Before the replay it computes again the cached data of the project's terms. Every name, universe level and term carries a word computed from it
   (a hash, whether it has a universe parameter, the range of its bound variables, and so on). A compiled file carries these words as they are, and the
   kernel believes them. So `Judge.lean` copies every constant of the modules outside the toolchain and the packages through Lean's constructors, which
   compute the words again, and it replays and compares the copies. Without this step, code that runs while a module is built can write one wrong bit
   into the compiled file of that module and so prove `False` with no axiom (`control/Forge.lean`). The words of Mathlib and of Lean's library are not
   computed again: those are downloads that the check trusts. In a measurement without the files in `Run`, computing them too took 1003 s
   and 11.9 GB of memory in place of 530 s and 5.7 GB.
   In the environment so built:
   * each of the six theorems has the statement in `Spec.lean` and depends on no axiom beyond the three standard ones;
   * no constant of `Spec` or of the modules of `Lean4k` depends on another axiom;
   * a constant of the compiled files that is also in this environment is the same in both;
   * a constant of these modules that is not in it is the compiler's `f._unsafe_rec` of a definition `f` that is.
   The replay leaves out `unsafe` and `partial` constants and generates recursors and constructors itself. So a compiled file can
   hold, under a name, something other than what the kernel checked: a `partial` definition in place of the recursor of a type of the module, by
   which `Verify.lean` reads a numeral in a statement as the right one while the kernel checked a weaker statement. `Judge.lean` reads nothing
   but the replayed environment for the statements and axioms, and rejects the difference itself. It runs with plain `lean`, `LEAN_PATH` unset,
   in a new directory that holds only it and `lean-toolchain`, so its imports are the toolchain's; it loads no environment extension or
   initializer of the project.
   The replay by module (point 8) shows neither this nor the following: it checks each module on top of its own imports, so two modules that each
   declare a theorem and prove it by the other's pass it, and loading them together leaves two theorems that prove each other, which the replay
   from an empty environment rejects.
7. Twenty-two controls are rejected. Eight test the parts of the check: a changed definition, a theorem from a new axiom, a forged line on the axioms, a
   hidden axiom, a proof that the kernel has not seen, and three instances that change what a numeral in a statement means, one of them the factor in the bound on the running time. Six run `./check.sh` itself on a
   changed copy of the tree: (A) an added `lakefile.lean` that builds other sources, (B) a weakened statement with an elaborator built by `run_elab`, which `Verify.lean`, run by itself, has to reject, and `./check.sh` at the word
   search,
   (C) a symbolic link to a directory with a macro, (D) compiled files that differ from their sources, an instance between `def «/-»` and `def «-/»`, and
   (E) an added `Package-overrides.json`. Three more are about proofs of `False` that the kernel has not seen: in a module with quote characters in its name,
   which `./replay.sh` has to reject and whose name `./check.sh` has to refuse, and in the root module `Lean4k.lean`, which `./replay.sh` has to reject.
   Two more are about the two things that points 4 and 6 are for: two theorems that prove each other, put under the main
   theorem, which `Verify.lean` passes and `./judge.sh` has to reject, and a module outside the library, which `./check.sh` has to refuse.
   One more is a recursor replaced by a `partial` definition, for the numerals 4 and 6 (`control/Swap.lean`, `control/SwapRounds.lean`): `Verify.lean` passes the copy, `./judge.sh` has to reject it
   at `Spec.T4` and `Spec.Rounds`, and `./check.sh` stops at the word search.
   Two more: the word search has to find a keyword that follows a digit; and a proof of `False` made by one wrong bit of cached data
   (`control/Forge.lean`), put under the main theorem, whose own proof is removed, passes `Verify.lean` and has to be rejected by `./judge.sh`, and
   `./check.sh` stops at the word search.
   The copies that the controls change have the whole project except `.lake`, which is copied or linked separately.
8. `leanchecker` replays with the kernel, on top of the compiled Mathlib, the compiled proofs of `Lean4k` and of every module under it,
   the root module included. It finds these modules itself among the compiled files under each root; point 4
   refuses the names by which a module under a root could be read from a file elsewhere. `judge.sh` replays Mathlib as well.
   `leanchecker` reads the compiled terms with the cached data that they carry, so it accepts a module with wrong
   data, a proof of `False` included. Only `judge.sh` finds that (point 6).

It does not show that the definitions say what one wants. For this read `Model.lean`, `ModelReal.lean` and the statements in `Spec.lean`, and for the
  bound on the number of improvements also the definitions in `Reduction/Core.lean`, `States/Basic.lean` and `Key/Defs.lean`. For the running time read the
  program in `Run/{Timed,Tests,Search,Solve}.lean`, with the number of operations in each line.

## What `check.sh` does not guarantee

* **Nothing about a tree that was written to deceive the check while it is built.** Building a Lean file can run arbitrary code with your
  rights (`run_elab` and other commands; the word search is not a proof that there is no other). Such code can do the following.
  * Put what it likes into the compiled file of its own module: a declaration that no kernel has seen, a `partial` definition in place of a recursor,
    wrong cached data in a term. `judge.sh` is there to reject these. It computes the cached data again, replays every constant from an empty
    environment and judges the statements in the result. `Verify.lean` and `replay.sh` do not reject all of them.
  * Put into a field of its own compiled file a value of another kind than the field has. `Judge.lean` reads each field as what Lean says it is, so
    reading such a value can crash the process or make it do something else. The check does not defend against this.
  * Write and start whatever your account can. It can replace other compiled files, among them those of Mathlib, whose cached data is
    not computed again, and the compiled files of the frozen modules,
    against which `Spec.lean` is compiled and which `Judge.lean` reads; change the script's temporary files; change `judge.sh`, `replay.sh` or
    `check.sh` after their hashes were compared; or start a process that does so later. Any of these can produce `OK`, and the check does not hold
    against it.

  So the check is meant to hold against code that only puts well-formed Lean values, however false, into the compiled file of its own module. The
  controls test known forms of this; that there is no other is not proved. For a copy from someone whom you do not trust, run it in a container that
  you throw away, and do not rely on the `OK` without reading the files that are not frozen.
* **One kernel.** `Judge.lean` uses the kernel and the replay of the Lean toolchain. It is not an independent checker, and an error in the kernel
  passes. Compiled files are read by mapping them into memory, so a file made by hand, or by code that runs during the build, could also attack
  the process that reads it.
* **A stronger judge exists.** The Lean FRO's [`comparator`](https://github.com/leanprover/comparator), which has a tag for Lean 4.34.0, builds a
  proof in a `landrun` sandbox, reads it through `lean4export` as text rather than from the compiled files, compares it with a trusted challenge
  file and replays it, also with other kernels. It addresses the first two items. `check.sh` does not use it: it needs Linux with Landlock and two
  more programs built from their repositories. `Judge.lean` follows it in judging what the kernel built from an empty environment.
* **The toolchain and Mathlib are trusted.** Lean, `lake`, `leanchecker`, the downloads in `.lake/packages` (compiled Mathlib among them, which `check.sh` neither
  searches nor replays) and the machine are taken as given. Delete any `.lake` directory that comes with a copy before you run `./setup.sh`.
* **`check.sh` itself is trusted.** Nothing protects `check.sh` and `FROZEN.sha256`, and `setup.sh` is not hashed. Read them or compare them with a copy you
  trust.
* The controls test known ways to get a false `OK`. They do not show that there is no other one.

The script deletes `.lake/build`, so do not run it twice at once in the same tree.
