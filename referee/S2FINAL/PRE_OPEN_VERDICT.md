# Pre-open verdict on ALGO_TARGET4.md (commit 94cadc18)

Written and pushed before opening: the author's code, CHANGES.md, STATUS.md, TESTS.md, and the earlier referee's code. (I saw only the file names in the folder, commit subject lines, and what the proof text itself says about them.)

**Verdict: PASS.** I found no gap in the final text and no required fix. Four optional wording points are at the end. This is a careful reading by one AI session plus a program, not a formal proof.

## Changed parts, checked by hand

| item | lines | result | why |
|---|---|---|---|
| Chains end in every regular state [A1] | 66 | ok | Bases are disjoint and nonempty, so B_{u_i} determines u_i. A first repeat goes back to u_0, which is in U, not Q. Fixed order makes the chain a function of the bases and Q. |
| 3.1, (E2) no {c,d}→{b}, (E3) size ≤ 3, 3.2 without circularity | 76–90 | ok | The equality case of (P1) at the owner of a claim leaves only {c,d}→{b}, which (E2) forbids. 3.2 moves to at most two goods, so it uses no claim. |
| Commits are arcs [R3] | 137 | ok | A 3-good edge forces the base {a_x}; so x is neither u nor in Q and the edge is hard. |
| Step 2, second point: old commits stay [A1, B31] | 145–149 | ok | Q and all chain bases are unchanged. A longer chain would need a q with E_q = B_e(u), which did not exist. K_v ⊆ Y misses all D_u. v keeps only a need, and no need lies in T_u as P′ is valid. e(v) = v since T is a claim. |
| 5.2 (landings) | 152 | ok | Kept landings meet zone(m), and zone(m) misses zone(m′) and J. A replaced arc in case 6 does not count. |
| 6.1 without 5.2 [A5] | 158 | ok | Loaded agents land only on agents loaded before them; an unloaded start is lazy, so nobody lands on it. |
| 6.2 after deletion of old (a) | 163–165 | ok | All remaining uses ("by 6.2" in 6.3, 7.1, 7.2) match the new (a), (b). No reference to a 6.2(c) is left. |
| 6.3, released giver, cycle alone is an exchange [A5, A6] | 170–178 | ok | The cycle is the leg of n′ closed by its own top, and the head is not used, so nobody moves twice. If β ∈ D_ℓ and ℓ is on the leg, the end is n_t = u, so again only the cycle. (E4) holds for both possible fallers. |
| 6.4 with ℓ ∉ C and its two uses [R1, A3] | 180–182 | ok | Case 5 has β ∈ Y. In case 6, ℓ is in S or soft. The condition is really needed (variant 1). |
| Case 6 with two cost goods [A9] | 193–197 | ok | \|D\| ≤ 2 holds by case 2 and 3.3. The second arc is an arc in the full pile with \|D\| ≤ 1, so the restart happens once. g₁ sits in zone(v), where nobody else is served later. |
| (I) and remarks (i)–(v) | 167, 199 | ok | The last giver fixes z_t and so n_t. A second leg with this giver closes the path, so nobody is released late. |
| 7.1, committed agents do not move [R4] | 203–205 | ok | A lazy committed agent is never landed on, so it moves only as a main, with a hard first arc. Then the leg is full or its last giver is in S: strict by 6.2. |
| 7.2 (E4) [A7] | 211–213 | ok | Loaded, not released i: D_i is in no pile of the path. Lazy v_i: either case 3 applied, or the fall is on a leg k ≥ i. For k = i, ℓ was not yet released; for direct k > i, T∩J had left Y. |
| 7.2 increase | 214 | ok | All ways to close are covered. A soft released ℓ on the closing leg would have closed the path at ℓ. |
| 7.3, 3.1 applies, commit of f [A8] | 216–221 | ok | f moves once, K_f ⊆ B_e ∪ Y is used by nobody else. x does not move, as b_x would come from another zone. The choice of the last p excludes a second faller with K_y ⊊ T. |

I also read the unchanged parts (Sections 1 to 4, 5.1, 8). No gap found.

## Program (`code/ref.cpp`, my own, from the text only)

C++20, integers only, 64-bit masks, at most 62 goods in planted states. It runs the reduction 1.1 (raw mode) and the algorithm with random choices of nodes, successors, orders, arcs, maximal g-paths, shields, g₁ and first main. In 4.2 it usually takes an arc whenever one of form (b) exists, which is harder on Section 7 than the text.

Asserted: 2.2 and 2.3 for every agent and base; every hypothesis (E1)–(E5) and the 3.2 assumption at every exchange; the conclusion of 3.1 from the definition of regular; (S1)/(S2) where the text claims them; goods and movers used once; 3.3, 3.4, 4.1, 4.2 (the failing bundle gives an allowed arc), 5.1, 5.2, (I), modes, disjoint legs, disjoint regions, holder bundles; 7.1 for mover types and commits; larger key each round; valid split; final EFX₀ from the raw definition, zero goods included. Lemmas 6.3 and 6.4 are also tried on the side at 25% of path steps, wherever their hypotheses hold.

Start states: `plant` (random), `path` (planted legs, chains, g-paths, landings, S/frozen stretches, commits), `fuzz` (mutations of states that hit rare branches), `raw` (random instances).

**Intact: 0 failures** in 15 runs (`code/jobs.txt`; the first two with address and undefined-behaviour checks). 554,708 planted and 1,327,025 mutated start states and 3,020,000 raw instances; 12,490,254 rounds. All counts: `code/counts_intact.txt`.

| part | count | part | count |
|---|---|---|---|
| exchanges checked | 9,624,395 | Section 7 reached (with commits) | 1,935,609 (199,737) |
| 4.2 calls | 7,085,697 | case 1 / 2 | 13,429 / 58,239 |
| 4.1 with path / chain | 269,398 / 39,623 | case 3 (p ≠ v; several nodes) | 167,814 (104,277; 28,004) |
| 5.1 cycles | 19,096 | case 4 | 126,763 |
| Step 2 commit (with old commits) | 3,096 (43) | case 5, b ∈ D / direct leg | 120,067 / 330,659 |
| 6.3 in the run / on the side | 41,291 / 90,727 | case 6 landing / S / frozen | 384,781 / 192,216 / 453,522 |
| 6.3 cycle alone / cheap | 6,361 / 462 | two cost goods placed / restart | 275,469 / 72,021 |
| 6.4 in the run / on the side | 117,525 / 202,949 | release S / soft | 261,714 / 121,592 |
| 7.1 (with commits) | 491,910 (92,877) | b ∈ D_ℓ | 12,892 |
| 7.3 plateau with p ≠ v / with old commits | 83,341 / 20,101 | 7.2 closings, by legs 1/2/3/4/5/≥6 | 394,228 / 369,901 / 126,325 / 22,973 / 3,592 / 29 |

## Broken variants (seed 12, 120,000 fuzz trials each): all fail

| no. | change | failures | what breaks |
|---|---|---|---|
| 1 | 6.4 also for ℓ ∈ C (tried on the side) | 219 | a commit is lost |
| 2 | case 6 without the restart | 2 | a holder's bundle contains an edge |
| 3 | no case 3 and no (E4) | 22 | new state violates (V3) |
| 4 | case 6 without the test b ∈ D_ℓ | 13 | (I) |
| 5 | Step 2 keeps landings with K_j ⊆ Y | 153 | a holder's bundle contains an edge |
| 6 | ℓ holds both cost goods | 1,372 | a good is held twice |
| 7 | 7.3 with the first p, not the last | 8 | the new commit is no claim |
| 8 | 4.2 without shields | 4,586 | 4.2 fails |
| 9 | every chain is {u} | 181 | 4.2 fails |
| 10 | s(z_t) any agent that needs t | 69 | (E5) |

## Limits

* Mutated states are strongly related, so the counts of rare branches come from few families. Without mutation they are rare: the restart came up only 1 to 4 times per 1.5 million attempts of the path planter.
* Step 2 commits with old commits: only 43. Six or more legs: 29. Raw instances seldom reach Section 7.
* At most 18 agents and 62 goods. Planted states need not be reachable from a greedy start.
* The program picks one valid arc owner x at random for each commit.

## Optional wording points (no effect on correctness)

1. Line 170: "all agents on the leg of u are loaded" should exclude the end n′ (and frozen agents). In Step 2 the end n′ may be unloaded; the proof only gives it its top and puts its base into J, so nothing breaks.
2. Line 205: "Goods that leave J come from Y" should say "from a pile Y of the path", since costs of earlier lazy mains have already left the current Y. The argument is the same, as no pile meets a D_u with u ∈ C.
3. Line 201: the direct leg is cheap, but (I) and "released" do not apply to it. One could say that its last giver is the main itself.
4. Line 3 (status) should be updated after this check.
