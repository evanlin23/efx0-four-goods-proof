# From the written proof to Lean

**Version.** This map was written for the text of commit 94cadc18. In [`proof/ALGO_TARGET4.md`](../proof/ALGO_TARGET4.md), the version in this repository (commit fcdf14d3d), the numbers of sections, lemmas, steps and cases are the same. The changes since then concern reasons and wording. Among them is the wording of some hypotheses, in Lemmas 3.1 and 6.3. No step, case or definition changed.

"Text" is `combine/simplify2/ALGO_TARGET4.md`, branch efx-k4-simplify2, commit 94cadc18236069b8d06c2a92b74b78c2c9789505. The Lean proof is the one of commit
6f43fbbc99ecc49afb0a85bdbf412240681c1692. Files are in `Lean4k/`. Names are in the namespace `EFX.K4`, most of them in `EFX.K4.Core`, except `EFX.target4`.

**Lean proves the same theorem, but it is not a line-by-line check of the text.** Some definitions differ (second table), and the path is organised differently (third table).
A row in the first table means that the Lean results do the work of this part of the text, not that the statements are the same. `BLUEPRINT.md` has more names, and which file uses which;
`DEVIATIONS.md` has the full list of differences, with the same numbers as here (it was written for the text of commit f719af9cd).

## Where each part of the text is

| text | what | Lean | file |
|---|---|---|---|
| Theorem 1 | the theorem | `EFX.target4`; `main`, `theorem1` | `Statement`, `Main` |
| 1.1 | critical agents; distinct subset sums | `lemma1_1`; `lemma1_2` | `S1/L1_1`, `S1/L1_2` |
| 2 | states, edges, admissible bases, φ | `IsState`, `IsEdge`, `Valid`, `HasSplit`, `Adm`, `Tab`, `phi` | `Core` |
| 2.1 | a valid split is EFX₀ | `lemma2_1` | `S2/L2_1` |
| 2.2 | edges at admissible bases | `edge_adm`, `edge_low`, `edge_b`, `edge_a`, `edge_lazy`, `tab_of_live`, `tab_edge`, `edge_three` | `S2/L2_2` |
| 2.3 | (P1), (P2) | `P1`, `P2`, `P2K` | `S2/L2_3` |
| 2, regular states, key | regular states exist; a pair (P,C) with the largest key | `TT`, `tt_nonempty`, `Better`, `Optimal`, `optimal_exists` | `Defs`, `S3/L3_0` |
| 2, chains, claims, commits | | `cend`, `Claim`, `IsCommit`, `CSys` | `Defs` |
| 3.1 | exchanges | `Flow`, `flow_state`, `flow_tt`, `flow_even`, `flow_strict`, `flow_phi`; along arcs: `Run`, `run_strict`, `run_even` | `S8/Flow`, `S8/Run` |
| 3.2 | own improvement | `lemma4_1` | `S4/L4_1` |
| 3, successor s | following s never repeats a frozen agent | `no_frozen_cycle`, `frozen_walk` | `S4/L4_3` |
| 3.3 | hard edges in J | `lemma4_3` | `S4/L4_3` |
| 3.4 | pair holders; children have no cycle; chains and zones | `lemma4_4a`, `lemma4_4b`; `parent_unique`, `lemma4_5b`; `chainEnd_cend`, `zone_disj` | `S4/L4_4`, `S4/L4_5`, `S4/L4_6` |
| 3.5 | easy cases | `lemma4_9`; the case S = U = ∅ is in `lemma6_2` | `S4/L4_9`, `S6/L6_2` |
| 4, arcs | | `IsOption` (hard arc), `IsLanding` | `Defs` |
| 4.1 | giving | `deliver_option`, `deliver_landing`, `deliver_good`; `deliver_option'`, `deliver_landing'` | `S5/L5_2`, `Helpers/w04/FirstMover` |
| 4.1 (c) | an agent takes the edge itself | `self_land` | `S6/SelfLand` |
| 4.2 | placement | `lemma6_3'`; for one good `place_one` | `S6/L6_3`, `S8/Place` |
| 5, held goods, pile | | `Ld`, `Ld.Ok`, `Hold`, `pile`, `Inv` | `S8/Load`, `S8/Inv` |
| 5, Steps 0 and 1 | load C and S | `lemma6_1`, `frame_exists`, `load_init` | `S6/L6_1`, `S8/Soft` |
| 5.1 | walks from S; U ≠ ∅ | `lemma5_7`, `lemma6_2` | `S5/L5_7`, `S6/L6_2` |
| 5, Step 2 | load the soft agents | `soft_commit`, `load_soft`, `load_all` | `S8/Soft`, `S8/Path` |
| 5.2 | landings are unique | `Ld.land_unique` | `S8/Load` |
| 6.1 | legs | `Ld.Nx`, `Ld.Acyc`, `Ld.end_exists`; last giver: `Ld.last_giver` | `S8/Load`, `Helpers/w02/MainLeg` |
| 6.2 | strict legs | `run_strict`; `cycle_opt`, `cycle_S` | `S8/Run`, `S8/Cycle` |
| 6.3 | a leg alone | `alone_self` (h1), `alone_node` (h2) | `S8/Alone` |
| 6.4 | a lazy node | `start_lazy` | `S6/Start` |
| 7, case 1 | the main has an arc | `main_arc` | `S8/Step` |
| 7, case 2 | | not needed (no. 13); size of the cost: `main_cost` | `S8/Step` |
| 7, case 3, and 7.3 | | `caseK`, `one_more` | `S8/CaseK`, `S6/MoreCommits` |
| 7, case 4, and 7.2 | the path closes | `cycle_main`; used in `main_add` | `S8/Cycle`, `S8/Step` |
| 7, cases 5 and 6 | the next main; b in the cost; release; g₁ | `main_leg`; `main_b`; `chp_ok`; `main_hold` | `S8/StepLeg`, `S8/Step` |
| 7, (I) and the remarks | | the invariants `Ld.Ok`, `Ld.Chs`, `Inv`, `PInv`, kept by `path_step` | `S8/Load`, `S8/Inv`, `S8/Path` |
| 7.1 | plateau | `lemma7_8`; `Quiet`, `Quiet.csys` | `S7/L7_8`, `S7/Stay` |
| 8 | the end | `path_step`, `path_contradiction`, `core_split`, `main` | `S8/Path`, `Main` |

The remark in Section 8 on the running time is not in Lean.

## Definitions that differ

| no. | text | Lean | reason |
|---|---|---|---|
| - | values ≥ 0 | natural numbers (`Model`). Rational values reduce to this by scaling. For real values the paper needs a sentence of its own; that step is not in Lean | the model was given |
| 2 | one set Q of pair holders | Q is split into H (`InH`: the base is a hard edge of an agent outside Q, or it is E_q′ for a q′ in H) and the rest Q⁰ (`InQ0`). Members of H are on the successor map (`Frame.nx`) | taken from `FULL_TARGET4.md`; Sections 3-5 were proved with it before the new text existed |
| 2 | q ∈ Q is a child of y if E_q ⊆ B_y ∪ J | `Child`: q ∈ Q⁰, and t_q ∈ B_y if q is not locked, E_q = B_y if q is locked. So members of H are never children; on the other hand, for a q that is not locked nothing is asked of the second good of E_q. So zones and chains can differ too | as above |
| 3 | an exit is never in Q. A path arc has a g-path and T = B_{q_k} or T = {h,g} | `IsOption`: the exit is not in Q⁰, but it can be in H. For a hard path arc only T = {h,g}, and the path is any chain of children, without a condition on g. T = B_{q_k} occurs only for landings; a pair holder whose base is a hard edge of an agent outside Q is in H | as above |
| 15 | so a leg enters z_t only from the owner of an arc | the walk from an exit in H can stay in H up to z_t (`HZ`). Then the owner of the arc can hand only the top of the exit to it (`One.top`). This raises Φ in every closed exchange (`run_top_false`). **This step has no counterpart in the text, and the text does not need one** | follows from nos. 2 and 3 |
| A1 | chains are defined in regular states, and end there | `cend` is defined in every state; if the chain does not end, it is the agent itself. For states that are maximal for (Φ,Σ) it is proved that chains end | no side condition in the definition |
| 12 | an algorithm: a valid split or an improvement | a contradiction from a pair (P,C) with the largest key, if no regular state has a valid split (`Ctx`). So Lean proves existence, not the algorithm | shorter in Lean |

## Steps that differ

All of them are proved in Lean **with the Lean definitions above**. Nobody has proved them with the definitions of the text, so the paper cannot take them over from Lean without a check.

| no. | text | Lean | reason |
|---|---|---|---|
| 5 | Step 1 loads S one agent after another | all of S at once: options with disjoint costs for as many agents as possible (`frame_exists`) | proved already |
| 6 | legs; at the end of 6.3 a leg can return to itself, and then only the cycle is carried out | one map `Ld.Nx` on all loaded and frozen agents and H, with the invariant that it has no cycle (`Ld.Acyc`) | the cycle in 6.3 cannot occur |
| 7 | 7.2: the path closes at p, with cases for the last giver | the cycle passes the last main v, whose arc is carried out in full (`cycle_main`). If it had no hard arc in full and no agent of S, two landings would go to the same agent, against 5.2 | one argument instead of the cases for p |
| 8 | case 6: if D = ∅, the leg is full and nobody is released | the last giver is always made cheap (put into `Ch`); if D = ∅ the held goods stay as they are. The exception is an exit in H and an arc without cost, where nothing changes | one case less |
| 9 | case 6: if \|D\| = 2, use 4.2 again with the pile {g₁} | the arc of v is chosen with an inclusion-minimal cost from the start; then g₁ can be placed at once (`place_one`, `main_hold`) | no second try |
| 10 | case 3 is for every node on the path, also n_t = v | `caseK` is only for agents z_t that fall on the path | only agents that fall matter in (E4) |
| 11 | 6.4: the good of K is in Y, or in the zone of an agent of U that is not loaded | `start_lazy`: it is outside the costs of commits, or in the zone of an agent of S or of any agent of U outside C | needed for the last giver in case 6 |
| 13 | case 2: if T strictly contains the base of e(v), there is one more commit | no such case. The path uses only \|D\| ≤ 2, and this holds since T meets the zone of v (`main_cost`). New commits still occur in Step 2 and in 7.3 | one case less |
| 14 | 7.3: the agents of the chain of v get their edges | the chain of v stays; that v has no chain is shown in the new state (`caseK`) | the exchange is the same for all v |
