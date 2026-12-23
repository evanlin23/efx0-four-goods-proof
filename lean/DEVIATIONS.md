# Where the Lean proof deviates from `ALGO_TARGET4.md`

**Version.** This list was written for the text of commit f719af9c. In [`proof/ALGO_TARGET4.md`](../proof/ALGO_TARGET4.md), the version in this repository (commit fcdf14d3d), the numbers of sections, lemmas, steps and cases are the same, except for three places. The old 6.2(a) is deleted, so the old 6.2(b), (c) are now 6.2(a), (b). Lemma 4.1 has a new part (c). Section 11 is new and is not part of the proof.
The text itself changed more, since it was corrected and extended. [`proof/CHANGES.md`](../proof/CHANGES.md) lists the changes.

Text: `combine/simplify2/ALGO_TARGET4.md`, branch efx-k4-simplify2, commit f719af9cd. Everything in this list is proved in Lean.

| no. | text | Lean | reason | status |
|---|---|---|---|---|
| 1 | Sections 1-4: exchanges 3.1, chains, zones, placement | the lemmas made for `FULL_TARGET4.md` (`S1`-`S6`), and `S8/Flow` for 3.1 | they were proved already and say what is needed | proved, with one-good placement (`S8/Place`) |
| 2 | Q is handled by children, chains and paths only; there is no set H | H stays: members of Q whose base is a hard edge of an agent outside Q. They are on the map `s`, and are not children | the definitions were in use already. For the paper the version of the text is shorter | - |
| 3 | arcs may have the whole base of a pair holder as edge | such edges are root options of the chain end, or belong to H; arcs are the options and landings of `FULL_TARGET4.md` 5.2 | as 2 | - |
| 4 | the key counts commits of lazy agents with any exit | the same (`IsCommit`). Such commits stay if Φ and Σ stay the same (7.1): `Quiet.csys` | - | proved |
| 5 | S is loaded by 4.2, step by step | a choice of options for S with disjoint costs and as many loaded agents as possible (`frame_exists`) | proved already | proved |
| 6 | legs, mains, "on the path", the cases of a leg that returns to itself | one map `Nx` on all loaded and frozen agents, and the invariant that it has **no cycle at all** | then the cycle case at the end of 6.3 cannot occur | proved |
| 7 | 7.2: the path closes at p; cases for the last giver of the closing leg | the cycle passes the last main v, whose arc is carried out in full. If it contains no option in full and no agent of S, then v lands, and the first option after v belongs to a released soft agent. By (I) another lazy agent leads to it by landings too, against 5.2 | one argument instead of the cases for p | proved (`cycle_main`) |
| 8 | case 6: with D = ∅ the leg is full and nobody is released | the last giver of the leg is always carried out cheaply. If D = ∅ it keeps its goods | one case less | proved |
| 9 | case 6: \|D\| = 2: apply 4.2 to v with the pile {g₁}, start again if there is an arc | the arc of v is chosen with an inclusion-minimal cost at the beginning; then g₁ can be placed | no restart | proved |
| 10 | 7.3 also for a node n_t = v whose z_t did not fall on the path | only for agents z_t that fall on the path | the other case is not needed: only agents that fall matter in (E4) | proved |
| 11 | 6.4 | `start_lazy`; the good of K may also lie in the zone of an agent of S or of an uncommitted agent of U | - | proved |
| 12 | the theorem as an algorithm | by contradiction from an optimal pair | shorter in Lean | - |
| 13 | case 2: T strictly contains the base of e(v): one more commit | not needed. The path uses only that the cost has at most two goods, and this holds since T is not inside J. New commits are still needed in Step 2 (`soft_commit`) and in 7.3 (`caseK`) | one case less | the bound is proved (`main_cost`) |
| 14 | 7.3: v gives its base away and the agents of the chain of v get their edges; then e(v) = v by 7.1 | the chain of v does not move: v gives K_f to f, and the rest of its base goes to J. That v has no chain is shown afterwards, in the new state: otherwise the base of v lies in J and is a hard edge of the next agent of the chain, so by 4.3 it strictly contains some K_j, which has two goods, while the base of v has two | the exchange is the same for all v. The text's variant was also proved in Lean; that proof is not in this project | proved (`caseK`) |
| 15 | exits are never pair holders; a pair holder whose base is handed on lies on the path of the arc, so the exit is z_t itself | a pair holder can be in H, and then it can be an exit w. The walk from w can stay in H up to z_t. If the owner of the arc has a cost, it is made cheap by handing only the top a_w to w (`One.top`, `HZ`); w hands on its whole base, z_t gets a whole edge and does not fall, and the node gets t | the sets H and Q⁰ come from FULL, where Lean had proved Sections 3-5 already. Every exchange with such a step raises Φ (`run_top_false`) | proved |

## The unclear places A1-A10

These are the items of `paper4/notes/TRANSCRIPTION_ISSUES_S2.md` (branch efx-k4-paper, 17e60ef6f).

| item | how the Lean settles it | status |
|---|---|---|
| A1 chains in a new state | `cend` is defined in every state: the end of the chain if the chain ends, otherwise the agent itself. That chains end is proved for states that are maximal for (Φ,Σ). In an exchange with equal Φ and Σ that is made of the moves in 7.1, chains and their ends do not change (`Quiet.cend_eq`) | proved; also for the new commits of Step 2 (`soft_commit`) and of 7.3 (`caseK`) |
| A2 full or cheap leg of a loaded main | an arc is cheap exactly if its owner is in `Ch`; mains do not matter. The arc of a committed agent is an option in full, so a cycle through it is an improvement (`cycle_opt`), and 7.1 is not needed there | proved |
| A3 β in the cost of a commit | excluded. `main_b` is only about the first leg of the main, whose last giver is in S, soft, or the main itself; `start_lazy` needs b outside the costs of commits | proved. S2's referee has a counterexample to 6.4 without this restriction (efx-k4-ref-simplify2, 848b3d304, F1) |
| A4 bases with four goods | every edge has at most three goods (`edge_three`), and the condition on claims is for three or more goods (`Flow.Ok.clm`) | proved |
| A5 6.3 before the path exists | `alone_self`, `alone_node` are about any set of loaded agents without a cycle, and do not mention a path. In Step 2 `Ch` is empty | proved |
| A6 only the cycle | does not occur, since the map has no cycle (no. 6). Only goods used by agents on the leg matter; this is the hypothesis `hl` of `alone_node` | proved |
| A7 (E4) in 7.2 | an invariant: no edge of a loaded agent outside `Ch` strictly contains `K_f`, for the exit f of an agent in `Ch` (`Ld.Ok.safe`). It is checked when an arc is added (`main_add`) and when an agent enters `Ch` (`chp_ok`) | proved |
| A8 the exchange in 7.3 | the step `One.sub` of `S8/Run`; the rest of the base of e(v) goes to J | proved |
| A9 two cost goods | no. 9: the cost is minimal, so either good can be g₁, and the pile is always the full pile. The held bundles stay harmless by the invariant `Hold.ok` | proved |
| A10 shielding | `lemma6_3'` | proved; for one good `place_one`, without shields |
