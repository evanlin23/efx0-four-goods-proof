# Blueprint

The proof in the paper ([`paper/main.tex`](paper/main.tex)) and in Lean. This list names the Lean declarations of every definition, lemma, proposition,
theorem and corollary of the paper, in the order of the paper. The proofs are the same, step by step. Theorem 8.1, the bound of `O(n⁵ + n³ m)` steps
for Algorithm 1, is proved in the paper only. Corollary 8.2 is proved in Lean. It bounds the steps of a procedure that goes through the phases of
Algorithm 1, tries candidates for the next state and tests each of them from the definitions.
[`lean/DEVIATIONS.md`](lean/DEVIATIONS.md) lists the differences in form and the small facts that were added.

The names are in the namespace `EFX.K4`, `EFX.K4.Core` or `EFX.K4.Run` unless they start with `EFX`. The file is written by `blueprint.py`, which checks that
all other statements of the paper have a name, that all names exist and that no section uses a directory of a later one. It does not check that a statement of
the paper means the same as its Lean version. That has to be read. Small helper lemmas in Lean that the paper does not mention are not listed.

## 1. Introduction

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Theorem 1.1 | `EFX.target4`, `EFX.target4_real`, `EFX.target4_ordered`, `theorem1`, `main` | `Statement.lean`, `StatementReal.lean`, `Main.lean` |

## 2. Overview and Algorithm

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Section text, reduced instances | `Core` | `Reduction/Core.lean` |
| Section text, relevant goods, safe sets, mild agents, K | `R`, `val`, `Safe`, `Mild`, `K` | `States/Basic.lean` |
| Definition 2.1 (holdings, scores and claims) | `MidPair`, `Hold`, `score`, `Claim` | `States/Basic.lean` |
| Section text, states, leftover goods, wanted goods, frozen and low agents, clean bundles | `IsState`, `J`, `Wanted`, `Frozen`, `Low`, `Clean` | `States/Basic.lean` |
| Definition 2.2 (valid states) | `Valid` | `States/Basic.lean` |
| Section text, the start state | `Start`, `start_exists` | `States/Exist.lean` |
| Section text, kinds of agents, key goods | `Small`, `Soft`, `Lazy`, `Middle`, `E`, `Leader`, `key` | `States/Basic.lean` |
| Section text, a state can finish | `IsFinish`, `CanFinish` | `States/Basic.lean` |
| Section text, Table 1 and improvements | `Change`, `MeasLt`, `Improves` | `Key/Defs.lean` |

## 3. Holdings and Claims

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Lemma 3.1 (reduction) | `Balanced`, `reduce_step`, `exists_step`, `core_of_balanced`, `reduce`, `EFX.target4_reduction` | `Reduction/Reduce.lean`, `StatementRounds.lean` |
| Section text, four relevant goods, safe sets of two goods | `ext4`, `val4`, `safe_two` | `Holdings/Sets.lean`, `Holdings/Claims.lean` |
| Lemma 3.2 (claims) (a) | `claim_low`, `claim_b`, `claim_a`, `claim_K`, `claim_safe` | `Holdings/Claims.lean` |
| Lemma 3.2 (claims) (b) | `mid_claim`, `mid_key`, `mid_other` | `Holdings/Claims.lean` |
| Lemma 3.2 (claims) (c) | `claim_hold` | `Holdings/Score.lean` |
| Lemma 3.2 (claims) (d) | `claim_pass` | `Holdings/Score.lean` |
| Section text, values from an ordered type | `exists_nat_values`, `exists_nat_instance` | `Reduction/Values.lean` |

## 4. States

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Lemma 4.1 (a) | `start_valid` | `States/Exist.lean` |
| Lemma 4.1 (b) | `finish_efx` | `States/Exist.lean` |
| Lemma 4.2 (kinds of agents) (a) | `Valid.not_wanted`, `Valid.two`, `Valid.pair_clean` | `States/Kinds.lean` |
| Lemma 4.2 (kinds of agents) (b) | `Valid.low_leader`, `Valid.leader_frozen` | `States/Kinds.lean` |
| Lemma 4.2 (kinds of agents) (c) | `Valid.kinds`, `Valid.two_goods` | `States/Kinds.lean` |
| Lemma 4.2 (kinds of agents) (d) | `Valid.no_want`, `Leader.claim` | `States/Kinds.lean` |

## 5. Trades

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Lemma 5.1 (changes) (E1), (E2) | `Changes` | `Trades/Change.lean` |
| Lemma 5.1 (changes) (a) | `Changes.wanted`, `Changes.low_top` | `Trades/Change.lean` |
| Lemma 5.1 (changes) (b) | `Changes.clean` | `Trades/Change.lean` |
| Lemma 5.1 (changes) (c) | `Changes.valid` | `Trades/Change.lean` |
| Section text, the choice of the state | `NoOwn`, `NoGain`, `noGain_of_max` | `Trades/Alone.lean`, `Trades/Valid.lean` |
| Lemma 5.2 (one agent alone) (a) | `NoOwn.three` | `Trades/Alone.lean` |
| Lemma 5.2 (one agent alone) (b) | `NoOwn.key`, `NoOwn.E_disj` | `Trades/Alone.lean` |
| Definition 5.3 (trades) | `Receives`, `Trade` | `Key/Defs.lean` |
| Section text, a trade from a list of agents | `ring_exists`, `trade_exists` | `Trades/Ring.lean` |
| Lemma 5.4 (trades keep the state valid) | `Trade.changes`, `Trade.valid` | `Trades/Valid.lean` |
| Lemma 5.5 (score of a trade) | `Trade.score`, `Trade.kinds` | `Trades/Score.lean` |
| Section text, the two consequences | `Trade.not_middle`, `Trade.full_two` | `Trades/Score.lean` |

## 6. Offers and the Small Agents

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Definition 6.1 (full agents) | `FullSys` | `Key/Defs.lean` |
| Section text, the choice of the state and the full system | `Final`, `final_exists`, `Final.calm` | `Loading/Final.lean` |
| Section text, the set W | `InW` | `Loading/Defs.lean` |
| Definition 6.2 (loadings) | `Load`, `L5`, `Lands` | `Loading/Defs.lean` |
| Section text, (H1), (H2), the pile | `Store`, `pile` | `Loading/Defs.lean` |
| Section text, walks and gifts | `Points`, `nx`, `Reach`, `Acyc`, `gift` | `Loading/Defs.lean` |
| Lemma 6.3 (walks are trades) (a) | `Load.ring_trade` | `Loading/Trade.lean` |
| Lemma 6.3 (walks are trades) (b) | `Load.walk_trade` | `Loading/Trade.lean` |
| Lemma 6.4 (landing) (a) | `Load.lands_unique`, `Load.lands_out`, `Load.lands_J` | `Loading/Landing.lean` |
| Lemma 6.4 (landing) (b) | `Load.land_chain` | `Loading/Landing.lean` |
| Lemma 6.4 (landing) (c) | `Load.land_soft` | `Loading/Landing.lean` |
| Lemma 6.5 (pile) | `Loaded.pile_claim` | `Loading/Pile.lean` |
| Lemma 6.6 (small agents) | `full_load`, `Loaded.small_offer`, `Loaded.small_add`, `small_load` | `Loading/Full.lean`, `Loading/Small.lean` |

## 7. The Remaining Agents

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Lemma 7.1 (full agents stay full) | `Trade.keep` | `Remaining/Keep.lean` |
| Lemma 7.2 (offers that contain $K_f$) | `Ready.last_leader`, `Ready.spare` | `Remaining/Spare.lean` |
| Lemma 7.3 (key good of a leader) | `Ready.key_good` | `Remaining/KeyGood.lean` |
| Proposition 7.4 | `Ready.step` | `Remaining/Step.lean` |
| Proposition 7.4, Step 1 | `Offer`, `Ready.offer` | `Remaining/Offer.lean` |
| Proposition 7.4, Step 2 | `Ready.not_reach` | `Remaining/Offer.lean` |
| Proposition 7.4, Step 3 | `Before`, `Ready.add_acyc`, `Ready.add_end`, `Ready.before`, `Ready.before_facts`, `Ready.release_L4`, `Ready.release_L5`, `Ready.release_load` | `Remaining/Release.lean`, `Remaining/Step.lean` |
| Proposition 7.4, Step 4 | `Ready.release_store` | `Remaining/Step.lean` |
| Section text, the proof of Theorem 1.1 | `Ready.all_loaded`, `Final.finish`, `theorem1` | `Remaining/Finish.lean`, `Main.lean` |

## 8. The Bound and Two Longer Runs

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Theorem 8.1 | in the paper only | |
| Section text, the number of improvements | `Good`, `IsRun`, `improvement_exists`, `nL_lt`, `tot_le`, `keyN_lt`, `rounds_lt`, `runs_exist`, `EFX.target4_rounds` | `Key/Defs.lean`, `Key/Count.lean`, `Key/Measure.lean`, `StatementRounds.lean` |
| Section text, the cost model | `Timed`, `op`, `Tab`, `tab`, `allT`, `anyT`, `findT`, `sumT`, `loopT`, `tryT`, `orT` | `Run/Timed.lean` |
| Corollary 8.2, the program | `solve`, `solveTab`, `solveCore`, `start`, `improve`, `phases`, `tryRings` | `Run/Solve.lean`, `Run/Search.lean` |
| Corollary 8.2, correctness | `pad_ok`, `skip_ok`, `start_ok`, `tryRings_none`, `loadSmall_ok`, `loadBig_ok`, `improve_ok`, `rounds_ok`, `solve_ok` | `Run/SolveOk.lean`, `Run/StartOk.lean`, `Run/RingsOk.lean`, `Run/SmallOk.lean`, `Run/BigOk.lean` |
| Corollary 8.2, the number of steps | `check_steps`, `tryRings_steps`, `improve_steps`, `solve_steps` | `Run/Cost.lean`, `Run/CostSearch.lean`, `Run/CostSolve.lean` |
| Corollary 8.2, the statement | `EFX.target4_runtime` | `StatementRuntime.lean` |
