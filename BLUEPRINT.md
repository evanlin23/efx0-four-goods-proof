# Blueprint

One proof, in the paper and in Lean. This list names the Lean declarations of every definition, lemma and theorem of the paper, in the
order of the paper. The paper prints only the main name of each statement. The proofs are the same. Appendix B of the paper lists the
small differences in form between the statements.

The names are in the namespace `EFX.K4` or `EFX.K4.Core` unless they start with `EFX`. The file is written by `blueprint.py`, which checks that
all names exist and that no section uses a directory of a later one. It does not check that a statement of the paper means the same as its Lean
version. That has to be read. Small helper lemmas in Lean that the paper does not mention are not listed.

## 1. Introduction (`paper/introduction.tex`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Theorem 1.1 | `EFX.target4_ordered`, `EFX.target4`, `EFX.target4_real` | `StatementReal.lean`, `Statement.lean` |

## 2. Reduction (`paper/reduction.tex`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Lemma 2.1 (a positive functional) | `exists_pos_functional` | `Reduction/Values.lean` |
| Lemma 2.2 (natural-number values) | `exists_nat_instance`, `exists_nat_values` | `Reduction/Values.lean` |
| text after Lemma 2.2 | `exists_embedding` | `Reduction/Values.lean` |
| text after Lemma 2.2 | `Critical` | `Reduction/Critical.lean` |
| Lemma 2.3 (leaving) | `exists_step`, `reduce_step` | `Reduction/Critical.lean` |
| Lemma 2.4 (distinct sums) | `core_of_critical` | `Reduction/Critical.lean` |
| Definition 2.5 (reduced instances) | `exists_names`, `Core` | `Reduction/Critical.lean`, `Reduction/Core.lean` |
| Proposition 2.6 (reduction) | `Reduced`, `EFX.target4_reduction`, `reduce` | `Reduction/Critical.lean`, `StatementRounds.lean` |

## 3. States (`paper/states.tex`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| text at the beginning | `Mild` | `States/Basic.lean` |
| text at the beginning | `Light` | `States/Basic.lean` |
| text at the beginning | `Locked` | `States/Basic.lean` |
| Definition 3.1 (edges) | `Safe`, `IsEdge` | `States/Basic.lean` |
| text after Definition 3.1 | `no_edge_safe`, `exists_edge` | `States/Edges.lean` |
| Definition 3.2 (admissible bases) | `Adm` | `States/Basic.lean` |
| Lemma 3.3 (edges at small bases) | `edge_low`, `edge_b`, `edge_a_light`, `edge_a_rank3`, `edge_lazy`, `edge_a` | `States/Edges.lean` |
| text after Lemma 3.3 | `edge_mild_a` | `States/Edges.lean` |
| Lemma 3.4 (pair bases) | `Tab`, `tab_of_live`, `tab_num`, `tab_edge`, `tab_facts` | `States/Basic.lean`, `States/Edges.lean` |
| text after Lemma 3.4 | `topE` | `States/Basic.lean` |
| Corollary 3.5 (edges are admissible) | `edge_shape`, `edge_three`, `edge_card`, `edge_adm` | `States/Edges.lean` |
| text after Corollary 3.5 | `piv`, `phi` | `States/Basic.lean` |
| text after Corollary 3.5 | `gap_mild` | `States/Scale.lean` |
| text after Corollary 3.5 | `phi_mild`, `phi_low` | `States/Scale.lean` |
| text after Corollary 3.5 | `phi_range` | `States/Scale.lean` |
| Lemma 3.6 (properties of the scale) | `P2`, `P2K`, `P3need`, `P3edge`, `safe_gt` | `States/Scale.lean` |
| text after Lemma 3.6 | `gap_locked`, `phi_exc` | `States/Scale.lean` |
| Definition 3.7 (states) | `IsState`, `J`, `Needed`, `Valid`, `Frozen`, `Free`, `Live` | `States/Basic.lean` |
| Definition 3.8 (valid splits) | `HasSplit`, `IsSplit` | `States/Basic.lean` |
| Lemma 3.9 (valid splits suffice) | `split_efx` | `States/Edges.lean` |
| Definition 3.10 (kinds) | `Low`, `Soft`, `Lazy`, `Zt`, `ZU`, `InS`, `InQ`, `E`, `tq`, `Hard`, `InU` | `States/Basic.lean` |
| Definition 3.11 (regular states) | `Regular` | `States/Basic.lean` |
| Lemma 3.12 (facts on the kinds) | `live_cases`, `inU_facts`, `hard_not_U`, `inU_edge`, `need_a`, `no_need_a`, `zt_facts`, `hard_live`, `free_of_card`, `inQ_card`, `E_card`, `tab_edge`, `inU_not_Q`, `inS_not_Q`, `not_needed`, `two_goods`, `small_ok` | `States/Regular.lean`, `States/Edges.lean` |
| Lemma 3.13 (existence) | `regular_exists` | `States/Regular.lean` |
| Definition 3.14 (children) | `Desc`, `zone`, `Host`, `Child` | `States/Basic.lean`, `States/Regular.lean` |
| text after Definition 3.14 | `host_of`, `not_child` | `States/Regular.lean` |
| Definition 3.15 (chains) | `nextC`, `ChainEnd`, `cend` | `States/Basic.lean` |
| Lemma 3.16 (chains end) | `desc_cend`, `cend_eq_or`, `cend_card`, `cend_last`, `cend_one`, `chain_ends` | `States/Regular.lean` |
| Definition 3.17 (claims) | `Claim` | `States/Basic.lean` |
| Definition 3.18 (commits) | `cst`, `CSys`, `nC`, `IsCommit` | `States/Basic.lean` |
| Definition 3.19 (the key) | `Sig`, `Lam`, `Improves`, `Maximal`, `Optimal`, `KeyLt` | `States/Basic.lean` |
| Lemma 3.20 (optimal pairs) | `Optimal.maximal`, `optimal_exists` | `States/Regular.lean` |

## 4. Exchanges (`paper/exchanges.tex`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| text at the beginning | `Falls` | `Exchanges/Exchange.lean` |
| Definition 4.1 (exchanges) | `Exchange` | `Exchanges/Exchange.lean` |
| Lemma 4.2 (exchange lemma) | `Exchange.cases`, `Exchange.loose`, `Exchange.need`, `Exchange.valid`, `Exchange.sig`, `Exchange.sig_le`, `Exchange.sig_lt`, `Exchange.regular` | `Exchanges/Exchange.lean` |
| text after Lemma 4.2 | `Maximal.no_exchange` | `Exchanges/Exchange.lean` |
| text after Lemma 4.2 | `Maximal.no_free_exchange` | `Exchanges/Frozen.lean` |
| Lemma 4.3 (no better pair) | `own_improvement` | `Exchanges/Frozen.lean` |
| text after Lemma 4.3 | `Maximal.claim` | `Exchanges/Frozen.lean` |
| Definition 4.4 (successors) | `exists_succ`, `Succ` | `Exchanges/Frozen.lean` |
| Lemma 4.5 (walks of frozen agents) | `shift_false`, `frozen_walk`, `no_frozen_cycle` | `Exchanges/Frozen.lean` |
| Lemma 4.6 (hard edges in J) | `hard_in_J` | `Exchanges/Frozen.lean` |
| Lemma 4.7 (better pairs) | `pair_adm`, `better_pair` | `Exchanges/Pairs.lean` |
| Lemma 4.8 (children) | `no_child_cycle`, `pair_J`, `child_top`, `parent_unique`, `child_locked` | `Exchanges/Pairs.lean` |
| Corollary 4.9 (zones) | `root_unique`, `zone_disj_J`, `zone_disj` | `Exchanges/Pairs.lean` |

## 5. Arcs (`paper/arcs.tex`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Definition 5.1 (g-paths) | `GStep`, `GPath` | `Arcs/Giving.lean` |
| Definition 5.2 (arcs) | `RootArc`, `PathArc`, `IsArc` | `Arcs/Giving.lean` |
| text after Definition 5.2 | `arc_sub`, `arc_two` | `Arcs/Run.lean` |
| Definition 5.3 (giving) | `Give` | `Arcs/Giving.lean` |
| text after Definition 5.3 | `give_nil` | `Arcs/Giving.lean` |
| Lemma 5.4 (giving) | `give_step`, `give_cost`, `give_chain`, `give_gpath`, `give_path`, `give_arc` | `Arcs/Giving.lean` |
| Lemma 5.5 (g-paths) | `gpath_unique`, `no_self_arc` | `Arcs/Placement.lean` |
| Lemma 5.6 (placement lemma) | `placement` | `Arcs/Placement.lean` |
| text after Lemma 5.6 | `descend` | `Arcs/Placement.lean` |
| text after Lemma 5.6 | `ZU`, `ZU.frozen` | `States/Basic.lean`, `Arcs/Run.lean` |
| text after Lemma 5.6 | `arc_zu` | `Arcs/Run.lean` |
| Definition 5.7 (gifts) | `Gift` | `Arcs/Run.lean` |
| text after Definition 5.7 | `Gift.root`, `Gift.give` | `Arcs/Run.lean` |
| text after Definition 5.7 | `Gift.gets` | `Arcs/Run.lean` |
| Definition 5.8 (runs) | `Run` | `Arcs/Run.lean` |
| Lemma 5.9 (run lemma) | `Run.no_hard`, `Run.main` | `Arcs/Run.lean` |
| text after Lemma 5.9 | `zone_small`, `Gift.small` | `Arcs/Run.lean` |
| text after Lemma 5.9 | `commit_facts` | `Arcs/Commits.lean` |
| Lemma 5.10 (commits stay) | `commits_stay` | `Arcs/Commits.lean` |
| Lemma 5.11 (no further commit) | `one_more` | `Arcs/Commits.lean` |
| Lemma 5.12 (second good of a leader) | `lazy_node` | `Arcs/Commits.lean` |
| Lemma 5.13 (claims on soft agents) | `soft_claim` | `Arcs/Commits.lean` |

## 6. Loading (`paper/loading.tex`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Definition 6.1 (loadings) | `Land`, `Load` | `Loading/Load.lean` |
| Definition 6.2 (walks) | `Act`, `Step`, `Reach`, `walk`, `Acyc` | `Loading/Load.lean` |
| text after Definition 6.2 | `gB`, `gD`, `Load.gift` | `Loading/Load.lean` |
| Lemma 6.3 (runs along walks) | `Load.open`, `Load.cheap_iff`, `Load.walk_inj`, `Load.close` | `Loading/Load.lean` |
| Lemma 6.4 (landing) | `Load.stray`, `arc_inU`, `Load.land_far`, `Load.land_only`, `Load.land_inj`, `Load.self` | `Loading/Load.lean` |
| Lemma 6.5 (loading one more agent) | `reach_update`, `reach_mono`, `Load.add` | `Loading/Load.lean` |
| Definition 6.6 (held goods) | `Hold`, `pile`, `Good`, `Coms` | `Loading/Hold.lean` |
| Lemma 6.7 (new arcs) | `Hold.exists_arc`, `split_of`, `Load.meets` | `Loading/Hold.lean` |
| Lemma 6.8 (loading the commits) | `acyc_empty`, `coms_hold`, `coms_load` | `Loading/Hold.lean` |
| Lemma 6.9 (loading $S$ and the soft agents) | `small_holds`, `small_load` | `Loading/Hold.lean` |

## 7. The Path (`paper/path.tex`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| Lemma 7.1 (ends of walks) | `Load.leg`, `ZU.succ`, `frozen_into_U`, `Load.next_cases`, `Load.end`, `Load.into_zt` | `Path/Walks.lean` |
| text after Lemma 7.1 | `Load.apart` | `Path/Walks.lean` |
| Lemma 7.2 (second good of an exit) | `Load.b_notin` | `Path/Walks.lean` |
| Lemma 7.3 (claims and released agents) | `Load.gB_sub`, `Load.claims` | `Path/Claims.lean` |
| Definition 7.4 (main agent) | `Main` | `Path/Finish.lean` |
| Lemma 7.5 (no main agent) | `Main.step`, `no_main` | `Path/Finish.lean` |
| text after Lemma 7.5 | `split_cost` | `Path/Finish.lean` |
| Theorem 7.6 (optimal pairs have valid splits) | `split_Q`, `optimal_split` | `Path/Finish.lean` |

## 8. The Algorithm and the Main Theorem (`paper/algorithm.tex`)

| Paper | Lean declarations | File in `lean/Lean4k` |
|---|---|---|
| text at the beginning | `efx0_of`, `theorem1`, `main`, `atMost4_of` | `Main.lean` |
| Lemma 8.1 (number of keys) | `Sig_range`, `nC_le`, `Lam_lt`, `keyS_lt`, `keyS_mono`, `cubic`, `improvement_exists`, `run_exists`, `run_lt` | `Algorithm/Key.lean`, `Algorithm/Rounds.lean` |
| Theorem 8.2 (number of improvements) | `EFX.target4_rounds` | `StatementRounds.lean` |
