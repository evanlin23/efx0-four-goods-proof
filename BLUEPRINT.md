# Blueprint

The proof in `paper/` and in Lean. This list names the Lean declarations of every definition, lemma, proposition and theorem of the paper, in the
order of the paper. The paper prints only the main names. Each section of the paper has its own directory in `lean/Lean4k`. The proofs are the same,
step by step. [`lean/DEVIATIONS.md`](lean/DEVIATIONS.md) lists the differences in form and the small facts that were added.

The names are in the namespace `EFX.K4` or `EFX.K4.Core` unless they start with `EFX`. The file is written by `blueprint.py`, which checks that
all statements of the paper have a name, that all names exist and that no section uses a directory of a later one. It does not check that a statement of
the paper means the same as its Lean version. That has to be read. Small helper lemmas in Lean that the paper does not mention are not listed.

## 1. Introduction (`paper/introduction.tex`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Theorem 1.1 | `EFX.target4_ordered`, `EFX.target4`, `EFX.target4_real` | `StatementReal.lean`, `Statement.lean` |

## 2. Reduction (`paper/reduction.tex`, `lean/Lean4k/Reduction/`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Section text, critical agents | `Critical` | `Reduction/Critical.lean` |
| Section text, real values are replaced by natural numbers (only in Lean) | `exists_pos_functional`, `exists_nat_values`, `exists_embedding` | `Reduction/Values.lean` |
| Lemma 2.1 (reduction) | `Reduced`, `EFX.target4_reduction`, `reduce` | `Reduction/Critical.lean`, `StatementRounds.lean` |
| Lemma 2.1, an agent that is not critical | `exists_step`, `reduce_step` | `Reduction/Critical.lean` |
| Lemma 2.1, different values for different sets | `core_of_critical` | `Reduction/Critical.lean` |
| Lemma 2.1, text after it, the names a, b, c, d | `exists_names`, `Core` | `Reduction/Critical.lean`, `Reduction/Core.lean` |

## 3. Bases, edges and states (`paper/states.tex`, `lean/Lean4k/States/`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Section text, critical agents that are mild or locked, and K (from the end of Section 2) | `K`, `Mild`, `Locked` | `States/Basic.lean` |
| Section text, edges, safe sets | `IsEdge`, `Safe`, `exists_edge`, `no_edge_safe` | `States/Basic.lean`, `States/Edges.lean` |
| Section text, admissible bases | `Adm` | `States/Basic.lean` |
| Lemma 3.1 (edges) | `edges_a`, `edges_b`, `edges_c` | `States/Edges.lean` |
| Lemma 3.1, exactly the edges at {a} | `edge_a`, `edge_a_light`, `edge_a_rank3` | `States/Edges.lean` |
| Lemma 3.1, text after it, the lead good | `topE` | `States/Basic.lean` |
| Lemma 3.2 (swapping one good) | `swap` | `States/Swap.lean` |
| Lemma 3.2, text after it, the scale | `piv`, `phi`, `phi_range` | `States/Basic.lean`, `States/Scale.lean` |
| Lemma 3.2, text after it, equation (1) | `phi_mild`, `phi_low`, `gap_mild`, `gap_locked` | `States/Scale.lean` |
| Lemma 3.3 (scale) | `P2`, `P3edge`, `safe_gt` | `States/Scale.lean` |
| Lemma 3.3, part (a) | `P2K` | `States/Scale.lean` |
| Lemma 3.3, part (b) | `P3need` | `States/Scale.lean` |
| Lemma 3.3, part (c) | `pair_adm` | `States/Swap.lean` |
| Lemma 3.3, text after it, states, loose and needed goods, frozen, free and low agents | `State`, `IsState`, `J`, `Needed`, `Frozen`, `Free`, `Low` | `States/Basic.lean` |
| Definition 3.4 (regular) | `Valid`, `Regular` | `States/Basic.lean` |
| Lemma 3.5 (splits) | `IsSplit`, `HasSplit`, `split_efx` | `States/Basic.lean`, `States/Edges.lean` |
| Lemma 3.6 (existence) | `regular_exists` | `States/Regular.lean` |
| Lemma 3.6, text after it, the kinds of agents | `Small`, `Soft`, `Lazy`, `Pair`, `E`, `tq`, `Leader` | `States/Basic.lean` |
| Lemma 3.7 (kinds) | `kinds_a`, `kinds_b`, `kinds_c`, `Soft.edge` | `States/Regular.lean` |
| Lemma 3.7, part (c) | `Lazy.free`, `Lazy.card`, `Pair.free`, `Pair.facts` | `States/Regular.lean` |
| Lemma 3.7, part (d) | `Lazy.edge` | `States/Regular.lean` |

## 4. Exchanges (`paper/exchanges.tex`, `lean/Lean4k/Exchanges/`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Section text, the sum, and the assumption of the section | `Sig`, `Maximal` | `States/Basic.lean` |
| Lemma 4.1 (small exchange) | `small_exchange` | `Exchanges/Small.lean` |
| Lemma 4.1, the common part of the proofs of Lemmas 4.1 and 4.4 | `Exchange`, `Exchange.valid`, `Exchange.regular`, `Exchange.sig_le`, `Maximal.no_exchange` | `Exchanges/Exchange.lean` |
| Lemma 4.2 (no better pair) | `own_a`, `own_b` | `Exchanges/Small.lean` |
| Lemma 4.2, text after it, the agents s(y) | `Succ`, `exists_succ` | `Exchanges/Runs.lean` |
| Definition 4.3 (runs) | `Run` | `Exchanges/Runs.lean` |
| Definition 4.3, fully, falling | `RFull`, `RFall` | `Exchanges/Runs.lean` |
| Definition 4.3, a run gives a state | `Run.exists`, `Run.exchange` | `Exchanges/Loose.lean`, `Exchanges/Runs.lean` |
| Lemma 4.4 (runs) | `Kind`, `Run.main` | `Exchanges/Runs.lean` |
| Lemma 4.4, its last sentence | `Run.no_pair`, `Run.two_goods` | `Exchanges/Runs.lean` |
| Lemma 4.4, nobody receives half | `Run.no_half` | `Exchanges/Runs.lean` |
| Lemma 4.5 (loose edges) | `loose_edges` | `Exchanges/Loose.lean` |
| Lemma 4.5, walks of frozen agents end | `frozen_walk`, `frozen_run` | `Exchanges/Loose.lean` |

## 5. Commits and the key (`paper/key.tex`, `lean/Lean4k/Key/`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Definition 5.1 (commits) | `CSys`, `gam`, `Lam`, `KeyLt`, `IsCommit` | `Key/Defs.lean` |
| Definition 5.1, text after it, the edge has three goods | `IsCommit.shape` | `Key/Survive.lean` |
| Lemma 5.2 (commits survive) | `commits_survive` | `Key/Survive.lean` |
| Lemma 5.2, text after it, the choice of P and C | `Optimal`, `optimal_exists`, `exists_csys` | `Key/Defs.lean`, `Key/Survive.lean` |

## 6. Loading (`paper/loading.tex`, `lean/Lean4k/Loading/`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Definition 6.1 (full, main and modest agents) | `Main`, `Modest`, `tm`, `Full` | `Loading/Defs.lean` |
| Definition 6.2 (loadings) | `Load`, `Hold`, `pile` | `Loading/Defs.lean` |
| Definition 6.2, text after it, landing, edges have two goods, exits of full pair agents | `Lands`, `Load.two`, `Load.lands` | `Loading/Landing.lean`, `Loading/Walks.lean` |
| Definition 6.3 (walks) | `Act`, `gift`, `Reach`, `Acyc`, `nx` | `Loading/Defs.lean` |
| Lemma 6.4 (gifts along walks) | `Load.run` | `Loading/Walks.lean` |
| Lemma 6.4, text after it, open and closed runs along walks | `Load.open`, `Load.close` | `Loading/Walks.lean` |
| Lemma 6.5 (landing) | `Load.land_inj`, `Load.land_end` | `Loading/Landing.lean` |
| Lemma 6.5, part (a) | `Load.land_none` | `Loading/Landing.lean` |
| Lemma 6.5, part (b) | `Load.land_run` | `Loading/Landing.lean` |
| Lemma 6.6 (small agents) | `small_load` | `Loading/Small.lean` |
| Lemma 6.6, the agents in F | `full_load` | `Loading/Full.lean` |
| Lemma 6.6, one more small agent | `small_step`, `take_apart`, `split_of` | `Loading/Small.lean` |

## 7. The main agents (`paper/mainagents.tex`, `lean/Lean4k/MainAgents/`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Section text, (L7), and the loadings of the section | `MLoad` | `MainAgents/Second.lean` |
| Lemma 7.1 (soft agents) | `MLoad.soft_end` | `MainAgents/Second.lean` |
| Lemma 7.2 (second good of a leader) | `MLoad.second` | `MainAgents/Second.lean` |
| Proposition 7.3 (one more main agent) | `Stage`, `Stage.step` | `MainAgents/Edge.lean`, `MainAgents/Step.lean` |
| Proposition 7.3, Step 1 | `Choice`, `Stage.step1` | `MainAgents/Edge.lean` |
| Proposition 7.3, Step 2 | `Stage.step2`, `Stage.release_v` | `MainAgents/Edge.lean`, `MainAgents/Step.lean` |
| Proposition 7.3, Step 3 | `Stage.step3` | `MainAgents/Conflict.lean` |
| Proposition 7.3, Step 4 | `Stage.load_v`, `Stage.find`, `Load.before_lazy`, `Load.full_exit`, `Load.release`, `Stage.hold_small` | `MainAgents/Step.lean`, `Loading/Add.lean` |
| Proposition 7.3, Step 5 | `Load.end_main`, `next_stage` | `MainAgents/Step.lean` |
| Proposition 7.4 (largest key) | `optimal_split` | `MainAgents/Step.lean` |
| Proposition 7.4, proof of Theorem 1.1 | `theorem1`, `main` | `Main.lean` |
| Theorem 7.5 (number of improvements) | `Improves`, `IsRounds`, `improvement_exists`, `rounds_lt`, `rounds_exist`, `EFX.target4_rounds` | `Key/Defs.lean`, `MainAgents/Rounds.lean`, `Key/Count.lean`, `StatementRounds.lean` |
