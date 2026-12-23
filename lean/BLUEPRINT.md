# Blueprint: where each step of the proof is in Lean

The Lean proof follows two texts, which are not in this folder:

- **FULL**: `FULL_TARGET4.md`, version a6920b9dd608c99fa754bd4f20579bbc1eb2dd4e. The folders `S1`-`S7` have its section numbers.
- **ALGO**: `ALGO_TARGET4.md`, commit f719af9cd. It proves the same theorem in a shorter way. The last part of the proof, the path (`S8` and the helper files), follows its
  Sections 5-8.

So Sections 1-5.7, 6.1-6.3, 7.4 and 7.8 of FULL are used, and not 5.8-5.10, 6.4-6.6, 7.1-7.3, 7.5-7.7, 8 and 9. `DEVIATIONS.md` lists the places where the Lean proof differs from
ALGO, and `LEAN_ISSUES.md` the ones where it differs from FULL.

All names are in the namespace `EFX.K4`, most of them in `EFX.K4.Core`, except `EFX.target4`. Files are in `Lean4k/`. The column "uses" gives the files with lemmas that the proofs
in this row use directly, by number (`L4_1`) or by path. It is taken from the compiled project. The definitions (`Core`, `Defs`, `Exch`) and the basic facts in `S2/Sets`, `S2/L2_2`, `S2/L2_3`, `S3/L3_0` and `S3/L3_2`
are used almost everywhere and are left out.

## Up to the cover of S

"FULL" and "ALGO" give the number of the result in the two texts. The Lean statement is the one of FULL.

| FULL | ALGO | Lean | file | uses |
|---|---|---|---|---|
| Theorem 1 | Theorem 1, 8 | `EFX.target4`; `main`, `theorem1`, `core_split` | `Statement`, `Main` | `L1_1`, `L1_2`, `L2_1`, `L6_1`, `L6_2`, `S8/Path` |
| 1.1 | 1.1, first part | `lemma1_1` | `S1/L1_1` | - |
| 1.2 | 1.1, second part | `lemma1_2` (scaling, no limit) | `S1/L1_2` | `L1_1` |
| 1, 2, definitions | 1, 2 | `Core`, `IsEdge`, `Adm`, `Tab`, `phi`, `IsState`, `Valid`, `HasSplit` | `Core` | - |
| 2.1 | 2.1 | `lemma2_1` | `S2/L2_1` | - |
| 2.2 | 2.2 | `edge_low`, `edge_b`, `edge_a`, `edge_a_light`, `safe_T3`, `edge_a_rank3`, `edge_lazy`, `tab_of_live`, `tab_edge`, `tab_facts`, `edge_adm`, `edge_three`, `edge_mild_a`, `edge_nonempty`, `exists_edge` | `S2/L2_2` | - |
| 2.3 | 2.3 | `P1`, `P2`, `P2K`, `P3need`, `P3edge`, `phi_mild`, `phi_low` | `S2/L2_3` | - |
| 3-5, definitions | 2-5 | `TT`, `Max2`, `Optimal`, `InQ`, `InH`, `InQ0`, `Child`, `cend`, `zone`, `Claim`, `IsCommit`, `CSys`, `IsOption`, `IsLanding`, `Frame`, `Ctx` | `Defs` | - |
| 3 | 2 | `tt_nonempty`, `optimal_exists`, `Optimal.max2`, `inU_facts`, `zt_facts` | `S3/L3_0` | - |
| 3.1 | 3.1, in part | `lemma3_1` | `S3/L3_1` | - |
| 3.2 | 3.1, in part | `lemma3_2` | `S3/L3_2` | - |
| 4.1 | 3.2 | `lemma4_1`, `lemma4_1_card` | `S4/L4_1` | `L3_1` |
| 4.3 | 3.3 | `lemma4_3`, `lemma4_3_card`, `no_frozen_cycle`, `frozen_walk` | `S4/L4_3` | `L4_1` |
| 4.4 | 3.4 (a), (b) | `lemma4_4a`, `lemma4_4b` | `S4/L4_4` | `L4_1` |
| 4.5 | 3.4 (c) | `parent_unique`, `lemma4_5a`, `lemma4_5b` | `S4/L4_5` | `L4_1`, `L4_4` |
| 4.6 | 3.4, chain and zone | `chainEnd_cend`, `desc_cend`, `cend_one`, `cend_card`, `no_chain_child`, `zone_disj_J`, `zone_disj` | `S4/L4_6` | `L4_4`, `L4_5` |
| 4.7 | - | `lemma4_7` | `S4/L4_7` | `L4_1`, `L4_4` |
| 4.8 | - | `lemma4_8` | `S4/L4_8` | `L4_4`, `L4_5` |
| 4.9 | 3.5 | `lemma4_9`, `live_cases` | `S4/L4_9` | `L4_3` |
| 5.1 | 4 | `not_needed`, `claim_owner` | `S5/L5_1` | - |
| 5.2 | 4.1 | `deliver_good`, `deliver_option`, `deliver_landing`, `deliver_cend`, `landing_cost` | `S5/L5_2` | `L4_5`, `L4_6`, `L5_3` |
| 5.3, 5.4 | 4, 5 (Step 1) | `exits`, `cost_nonempty`, `option_host` | `S5/L5_3` | `L4_4`, `L4_5`, `L4_6`, `L4_7`, `L5_1` |
| 5.5 | 5 | `frame_of_cover`, `landing_inj` | `S5/L5_5` | `L4_3`, `L4_5`, `L4_6`, `L5_2`, `L5_3` |
| 5.6 | 3.1, in part | `lemma5_6`; `kind_cases`: what each kind of move does to φ | `S5/L5_6`, `S5/Kinds` | `L3_1`, `L4_1`, `L4_3`, `L4_4`, `L4_5`, `L4_6` |
| 5.7 | 5.1 | `lemma5_7`; `apply_moves`: several moves at once give a state; `hop_edge`, `src_disj`, `exists_step`: one step of the map s | `S5/L5_7`, `S5/Moves`, `S5/Walk` | `L4_1`, `L4_4`, `L4_5`, `L4_6`, `L4_7`, `L4_9`, `S5/Kinds`, `L5_1`, `L5_2`, `L5_3`, `L5_5`, `L5_6` |
| 6.1 | 5 (Step 1) | `lemma6_1`, `frame_exists` | `S6/L6_1` | `L4_3`, `L4_5`, `L4_6`, `L4_9`, `L5_1`, `L5_2`, `L5_3`, `L5_5`, `S5/Walk`, `L6_3` |
| 6.2 | 5.1 | `lemma6_2` | `S6/L6_2` | `L4_4`, `L4_5`, `L4_6`, `L4_9`, `L5_7`, `S5/Walk` |
| 6.3 | 4.2 | `lemma6_3`, `lemma6_3'`; `self_land` | `S6/L6_3`, `S6/SelfLand` | `L4_4`, `L4_5`, `L4_6`, `L4_9`, `L5_1`, `L5_2`, `L5_3`, `S5/Moves` |
| 7.4 | 3.1, in part | `Phi_le`, `Phi_lt`, `Sig_le`, `Sig_lt` (for whole states, without the table of gains per type) | `S7/L7_4` | `L4_1`, `S5/Kinds` |
| 7.8 | 7.1 | `lemma7_8`; `Quiet`, `Quiet.csys`, `Quiet.cend_eq`: the moves that are left when Φ and Σ are equal keep chains and commits | `S7/L7_8`, `S7/Stay` | `L4_1`, `L4_4`, `L4_5`, `L4_6`, `S5/Kinds`, `L5_1`, `L5_7`, `S5/Walk`, `L7_4` |

`Exch` (file `Exch`) is the definition of an exchange, and `S2/Sets` has the arithmetic of subsets of {a,b,c,d}. FULL has no 4.2.

## The path

| ALGO | Lean | file | uses |
|---|---|---|---|
| 3.1 | `exch_of`: when a new state is an exchange; `no_exch` | `S6/Improve` | `L5_6`, `L7_4` |
| 3.1 | `Flow`: many movers at once; `flow_state`, `flow_tt`, `flow_even`, `flow_strict`, `flow_phi` | `S8/Flow` | `L4_4`, `L4_5`, `L4_6`, `S5/Kinds`, `L5_6`, `S5/Moves`, `S5/Walk`, `S6/Improve`, `L7_4` |
| 4.1 | `FM`, `deliver_option'`, `deliver_landing'`, `deliver_cend'`: deliveries that satisfy the hypothesis `hp` of `lemma7_8` | `Helpers/w04/FirstMover` | `L4_5`, `L4_6`, `L5_2`, `L5_3` |
| 3.1, 4.1, 7.1 | `One`, `Run`: an exchange along arcs; `run_flow`, `run_strict` (an improvement), `run_even` (no improvement, and the commits stay) | `S8/Run` | `L4_1`, `L4_4`, `L4_5`, `L4_6`, `S5/Kinds`, `L5_1`, `L5_2`, `L5_3`, `L5_7`, `S5/Walk`, `S7/Stay`, `S8/Flow`, `Helpers/w04/FirstMover` |
| 7.3; 5 (Step 2) | `one_more`: one more commit is an improvement; `soft_to_lazy`: a soft agent moves to K | `S6/MoreCommits` | `L3_1`, `L4_1`, `S5/Kinds`, `S5/Walk`, `S7/Stay` |
| 6.4 | `start_lazy`; `option_bundle`, `commit_option` | `S6/Start` | `L4_3`, `L4_4`, `L4_5`, `L4_6`, `L4_9`, `S5/Kinds`, `L5_6`, `S5/Walk`, `L7_4`, `L7_8` |
| 5, 5.2 | `Ld`, `Ld.Ok`, `Ld.Nx`, `Ld.Acyc`; `Ld.land_unique` (5.2), `Ld.next`, `Ld.end_exists` | `S8/Load` | `L4_4`, `L4_5`, `L4_6`, `L4_9`, `L5_1`, `L5_2`, `L5_3`, `S5/Walk`, `S8/Run` |
| 5, 7 | `Hold`, `pile`, `Inv`, `PInv`; `pile_facts` | `S8/Inv` | `S8/Load` |
| 6.1 | `Ld.gv`: what an agent on a walk hands to the next one; `Ld.one`, `Ld.noK`, `Ld.nx_inj` | `Helpers/w06/Walk` | `L4_5`, `L4_6`, `S5/Kinds`, `L5_1`, `L5_2`, `L5_3`, `S5/Walk`, `S8/Load`, `S8/Run` |
| 5.1, 7.2 | `cycle_run`, `cycle_opt`, `cycle_loaded`, `cycle_S`, `cycle_main` (7.2) | `S8/Cycle` | `L4_3`, `L4_4`, `S5/Walk`, `S8/Flow`, `S8/Load`, `S8/Run`, `Helpers/w06/Walk` |
| 6.3 | `alone_self` (h1), `alone_node` (h2); `alone_run`: the exchange | `S8/Alone`, `Helpers/w06/AloneRun` | `L4_6`, `S5/Kinds`, `S5/Walk`, `S8/Flow`, `S8/Load`, `S8/Run`, `Helpers/w06/Walk` |
| 7.3 | `caseK`; `caseK_run`: the exchange | `S8/CaseK`, `Helpers/w06/CaseKRun` | `L4_1`, `L4_3`, `L4_4`, `L4_5`, `L4_6`, `S5/Kinds`, `L5_1`, `L5_2`, `L5_3`, `S5/Walk`, `S6/MoreCommits`, `S6/Start`, `S7/Stay`, `S8/Flow`, `S8/Load`, `S8/Run`, `Helpers/w06/Walk` |
| 4.2, for one good | `place_one` | `S8/Place` | `L4_4`, `L4_5`, `L4_6`, `L5_1`, `L5_2`, `L5_3`, `L6_3`, `S6/SelfLand` |
| 5, Steps 0-2 | `load_init` (0, 1), `soft_commit`, `load_soft` (2) | `S8/Soft`, `Helpers/w07/SoftAux` | `L4_3`, `L4_6`, `L4_9`, `L5_1`, `L5_2`, `L5_3`, `S5/Walk`, `L6_2`, `L6_3`, `S6/MoreCommits`, `S6/Start`, `S7/Stay`, `S8/Alone`, `S8/Cycle`, `S8/Inv`, `S8/Load`, `S8/Run` |
| 7, the arc of the main | `main_arc` (4.2, case 1), `main_cost` (size of the cost), `main_add` (7.2, 7.3), `main_b` (6.3 (h2), 6.4) | `S8/Step` | `L4_3`, `L4_5`, `L4_6`, `L4_9`, `S5/Kinds`, `L5_3`, `S5/Walk`, `L6_3`, `S6/Start`, `S8/Alone`, `S8/CaseK`, `S8/Cycle`, `S8/Inv`, `S8/Load`, `S8/Run` |
| 7, cases 5 and 6 | `main_leg`, `main_hold`, `add_hold`, `cost_ne`, `chp_ok`; `Ld.last_giver` | `S8/StepLeg`, `Helpers/w02/MainLeg` | `L4_4`, `L4_5`, `L4_6`, `L4_9`, `L5_1`, `L5_2`, `L5_3`, `S5/Walk`, `S8/Inv`, `S8/Load`, `S8/Place`, `S8/Run`, `S8/Step`, `Helpers/w06/Walk` |
| 5, 7, 8 | `load_all`, `path_step`, `path_contradiction` | `S8/Path` | `L4_6`, `S5/Walk`, `L6_2`, `S8/Inv`, `S8/Load`, `S8/Soft`, `S8/Step`, `S8/StepLeg`, `S8/Run` |

### How the path is proved

1. **The situation.** `core_split` assumes that no state of TT\* has a valid split. It takes an optimal pair (P,C) (`Ctx`) and options for the agents of S (`Frame`). By `lemma6_2`
   the set U is not empty. `path_contradiction` derives `False`.
2. **Loaded agents.** `Ld` holds an arc for each loaded agent, and a set `Ch` of agents whose arc is carried out only *cheaply*: the exit z_t gets b and not the whole edge. If the
   exit is in H and the walk from it stays in H until some z_t (`HZ`), it gets only its top. ALGO calls
   these agents released, or says that their leg is direct. The conditions on the arcs are in `Ld.Ok`. One of them, `Ld.Ok.safe`, is (E4) of ALGO 3.1: no edge that is handed out in full
   strictly contains K_f for an agent f that falls.
3. **One map.** `Ld.Nx` leads from a loaded agent to the exit of its arc, and from an agent that is frozen or in H to its successor. A walk can stop only at an agent of U that is not
   loaded (`Ld.next`). The map never has a cycle (`Ld.Acyc`), so every walk ends at such an agent (`Ld.end_exists`).
4. **Exchanges.** A set of steps along the map is a `Run`. If it contains an option in full, or if an agent of S gets something, it is an improvement (`run_strict`). Otherwise Φ, Σ and the
   commits stay the same (`run_even`), and one more commit or one lazy agent less is an improvement (`one_more`, `start_lazy`).
5. **Holders.** The goods of J that are set aside as costs are held by free agents (`Hold`), so that no bundle strictly contains an edge of another agent. The other goods of J are the `pile`.
   If the pile can be placed as well, there is a valid split; otherwise there is a new arc (`lemma6_3'`).
6. **Loading.** First the committed agents and S are loaded, then the soft agents one after another (`load_init`, `load_soft`, together `load_all`). Now `Ch` is empty.
7. **One step.** The *main* v is a lazy agent that is not loaded. It has an arc in the pile (`main_arc`). The arc can be added, and no cycle arises (`main_add`, with `cycle_main` and `caseK`).
   The walk from v then ends at another lazy agent v′ that is not loaded (`main_leg`). The last loaded agent before the first z_t on this walk enters `Ch` (`chp_ok`), and the holders are changed
   (`main_hold`). If its exit is in H and its arc has no cost, nothing has to change (`add_hold`). The next main is v′. This is `path_step`.
8. **The end.** Each step loads one more agent, so there cannot be infinitely many steps. This is the contradiction.

## Modelling decisions

1. **Contradiction instead of "a split or an improvement".** From FULL Section 6 on, `Ctx` says that (P,C) is optimal and that *no* state of TT\* has a valid split. So each lemma can end in
   `False`.
2. **`Max2`** (no state of TT\* has a larger (Φ,Σ)) is all that Sections 4-5 use of the choice of (P,C). The commits and the full key come in later, in `Ctx`.
3. **Chains.** FULL fixes the choice of the next agent on a chain "once for each u" and maximises over these choices. Here it is a function of the set of possible next agents (`nextC`), so
   it is part of the state, and equal chains for equal states are automatic (used in 7.8). The maximum is then over pairs (P,C) only.
4. **An exchange is its new state** (`Exch P P'`): every agent keeps its base or has one of the kinds (i)-(vi) of FULL 5.6. So 7.4 is a statement about two states: each agent that falls is
   balanced by the member of low_t that holds {t} afterwards. Walks and arcs are only used to build P'.
5. **Successor map.** `Frame.hop` is the map s of FULL 5.5 on agents outside Q⁰; agents on the path of an option are passed over in one step. On the path, `Ld.Nx` takes its place.
6. **φ is explicit** (`phi`), not "some function with these properties".
