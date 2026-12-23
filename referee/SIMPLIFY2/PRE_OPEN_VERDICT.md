# Pre-open verdict on combine/simplify2/ALGO_TARGET4.md (at f719af9)

Written before opening `combine/simplify2/code/`, `TESTS.md`, `STATUS.md` or any other referee's work. Of `FULL_TARGET4.md` I read only lines found by a search for the class names (about line 27 to 32, and a few others the search printed).
One AI session did this review. Tests are not a proof, and the hand check is not a formal proof.

## Verdict: PASS WITH FIXES

I found no gap that breaks the theorem. One lemma (6.4) is **false as stated**. The proof only uses it in a true special case, so one added hypothesis repairs it. The other items are wording or a missing line.

## Issues (line numbers of ALGO_TARGET4.md)

**F1 (required), L177-178, Lemma 6.4; also L201.** "Let β be as in (h2)" allows β ∈ D_ℓ with ℓ ∈ C. Then z_t takes a good of the cost of a commit, the commit of ℓ is destroyed, and |C| falls by 1, which outweighs the gain in −Λ. "All commits stay by Lemma 7.1" is then false, as is the sentence of 7.1 that all moved goods come from other regions, from Y, or from zones of agents that are not loaded.
Explicit state (n = 4, 8 goods; each agent as good:value):
 agent 0: 0:13 4:6 5:5 6:4, base {0} (z_0); agent 1: 0:18 5:12 1:11 2:3, base {1,2} (lazy, the node of 0);
 agent 2: 3:59 1:37 6:33 5:19, base {3}; agent 3: 3:11 7:5 6:4 5:3, base {5,6} (lazy, top 3), committed with T = {4,5,6}, exit agent 0, D = {4}.
 The head gives {4} to agent 0 and {0} to agent 1. Φ and Σ do not change, and the only commit is lost.
 The program met this 56,609 times when it tested the lemma as stated, and it was never an improvement.
 It does no harm because the two calls are safe: in case 5 (L188) β ∈ Y, and in case 6 (L193) ℓ is in S or soft. *Fix:* add "and, if β ∈ D_ℓ, that ℓ ∉ C" to 6.4, and say at L193 why it holds. (6.3 does not need this: it is strict, so C′ = ∅.)

**F2 (small), L77, (E3).** It speaks of new bases with three goods, but the proof of (V3) needs |Y| ≥ 3 to imply |Y| = 3. Safe sets with four goods are admissible. *Fix:* "no new base has more than three goods, and one with three goods is ...".

**F3 (small), L135, Step 0.** A commit must be shown to be an arc: its exit x must satisfy x ≠ u and x ∉ Q. True, because T_u has three goods, so B_x = {a_x} by 2.2. *Fix:* add this line.

**F4 (small), L200, proof of 7.1.** "No committed agent moves, since its leg is full" is not the right reason: the leg of a committed main can be a cheap closing leg with a released last giver in S. The claim is still true, because the first arc of a committed agent is hard, so the leg is either full with ℓ = u or has its last giver in S. Both are strict by 6.2.

**F5 (small), L182 against L204.** "If the main m_i is loaded, take its leg, in full" is wrong when that leg closes the path and its last giver was released. L204 has the right rule.

**F6 (small), L125 and L127.** The shields must be made one after another, since two members of N may have the same K_j. Alternative (b) also needs the standing assumption that there is no improvement (it is used for x = m), which the statement does not mention.

**F7 (cosmetic).** 6.2(a) (L161) is never cited. 7.1 is stated for 7.2 as well, but 7.2 always has (S1) or (S2), so 7.1 is needed only for 6.4 and 7.3. L210 should cite remark (ii) for "is not released", since the leg of p must also not lose its last giver later.

## Lemma by lemma (hand check)

| item | complete as written? | uses | remarks |
|---|---|---|---|
| 1.1 | yes | - | deletion order and perturbation correct, zeros included |
| 2.1, 2.2, 2.3 | yes | 1.1 | table rows rechecked; also checked by program for all 64,984 value vectors with top ≤ 40 |
| regular states exist | yes | 2.2 | |
| 3.1 | yes, with F2 | 2.2, 2.3, 3.2 | no circle: 3.2 uses 3.1 only without claims. The case o: K_o → {b_o} is excluded by (E2) |
| 3.2, successor walk, 3.3 | yes | 3.1 | 3.3: the frozen mild agent at {b} getting {c,d} is handled, since s(x) rises |
| 3.4, 3.5 | yes | 3.1-3.3 | |
| 4.1 | yes | 3.4, P1 | g is used exactly once in all forms |
| 4.2 | yes, with F6 | 3.4, 4.1, 3.1 | the owners x = m, x ∈ Q and the others are a complete list |
| Step 0, Step 1, 5.1 | yes, with F3 | 4.1, 4.2, 3.3, 3.1 | |
| Step 2 | yes | 4.2, 3.3, 6.3 | the three bullets are complete; the commit C ∪ {v} is valid in the new state |
| 5.2 | yes | disjoint zones and costs | the arc must meet the zone, and Step 2 and case 1 ensure it |
| 6.1, 6.2 | yes | 5.1, 5.2, 4.1 | |
| 6.3 | yes | (I), 5.2, 6.2, 3.1 | inner cycle correct; the argument that a released ℓ′ is in S is correct |
| 6.4 | **no, F1** | 3.1, 7.1 | true for ℓ ∉ C |
| case list 1-6 | complete | 3.3, 4.2 | hard exits are frozen or in S; \|D\| = 2 occurs only as described, and the second try has \|D\| ≤ 1 |
| (I) and remarks | yes, with F5 | 5.1, 5.2 | |
| 7.1 | yes for ℓ ∉ C, with F4 | 3.1, 4.1, 6.2 | |
| 7.2 | yes | case 3, (I), 5.2, 6.2 | see below |
| 7.3 | yes | 7.1, 7.2, 3.2 | choosing the last node on the path is really needed |
| 8 | yes | | finite key |

**Potential.** Case by case: 3.2, 3.3, 3.4(c), 4.2 (x = m), 5.1, 6.3 and 7.2 raise (Φ,Σ). Step 2 (hard T ⊆ Y) and case 2 raise |C| with Φ, Σ fixed. 7.3 raises (Φ,Σ) or |C|. 6.4 raises (Φ,Σ) or lowers Λ with |C| fixed, given F1.

**(E3)/(E4) in 7.2.** For a faller f and a triple T handed out by a lazy main v_i: if the node of f was on the path when T was chosen, case 3 took over (f ≠ x, as x receives T). Otherwise the last giver of f's leg was not released at that time, or the leg is a later direct leg, and a good of K_f lies outside zone(v_i) ∪ Y_i or was taken from the pile before. For a triple of a loaded agent the regions are disjoint. I found no missing sub-case.

## Program

`code/ref.cpp`: my own C++ code from the text, exact integers, 64-bit masks. It makes the free choices at random (orders, nodes, s, g-paths, the first main, and about half the time *any* arc allowed by the definition rather than the one from the proof of 4.2). Every exchange is checked for (E1)-(E5) and (S1)/(S2). Regularity, the commit system and the key are then recomputed from the definitions. Every split is checked against EFX₀ with zero-valued goods. Also asserted: 5.1, 5.2, disjoint regions, (I), disjoint legs, 4.1, and 7.1 (movers).
States are planted, planted as long paths, or mutated with coverage feedback; n is 2 to 10.

| run | size | failures |
|---|---|---|
| Section 2 facts, all value vectors with top ≤ 40 | 64,984 agents | 0 |
| planted and mutated states | 11,357,199 states, 35,762,487 rounds (853,645 run on until a split) | 0 |
| random raw instances with ties, zeros, reduction 1.1 | 3,613,316 instances | 0 |
| H3/data/*.txt, 822 instances × 30 random runs | 24,660 runs | 0 |
| H3/data/thmX, 80,351 instances × 30 (`att1.log` has none) | 2,410,530 runs | 0 |

`efx/k4n6/` is not in this checkout, so its certified n = 6 instances were **not** run. Some n = 6 instances are in `thmX/plant*.txt`.
The planted runs come from three builds of the program. The later builds only added counters, a planter, and the test for F1.

Counts on planted states (all in `code/counts_planted.txt`):

| case | count | case | count |
|---|---|---|---|
| case 1 | 1,088,146 | 6.3 h1: outer / cycle at u / inner | 1,017,647 / 282,947 / 67,213 |
| case 2 | 889,323 | 6.3 h2: outer / cycle at u / inner | 524,553 / 87,914 / 20,062 |
| case 3 (p = v / p before v) | 272,240 / 104,130 | 6.3 cheap, ℓ′ released in S | 8,235 |
| case 4 (of these n_t = v) | 1,893,632 (543,566) | 6.4 | 840,223 |
| case 5 (of these direct legs) | 5,285,522 (4,392,062) | 7.2 | 7,113,842 |
| case 6 | 6,389,929 | 7.2 closed by a landing | 680,152 |
| case 6 with \|D\| = 2 | 750,999 | 7.2 with a cheap closing leg | 140,229 |
| release in S / soft | 851,157 / 326,374 | 7.3 (Φ, Σ equal) | 376,370 (311,027) |
| landing on a loaded agent (leg steps) | 1,875,365 | faller together with a triple | 916,408 |
| Step 2: hard T ⊆ Y / landing with K_j ⊆ Y | 118,351 / 279,661 | ≥ 2 / ≥ 3 fallers | 760,802 / 135,020 |
| paths with ≥ 3 / ≥ 4 legs before closing | 947,126 / 115,319 | plateau of 7.1 with C ≠ ∅ | 85,044 |

All classes occur as hard exits, on g-paths and in chains (H, mild and severe, each also locked where this is possible; light agents only as frozen exits, as expected; three-good agents only as exits).

## Broken variants (all must fail, and all do)

| variant | result |
|---|---|
| 1 no loading of soft agents before the path | 16,672 failures (landing on an agent with no arc, meeting regions, incomplete splits, (E4)) |
| 2 landings with K_j ⊆ Y loaded and not used | 4,463 failures, 954 of them invalid splits. No soft agent was landed on twice here |
| 8 as 2, and landing costs stay in the pile, so that a soft agent **is** landed on twice | 71 double landings, 11,468 failures, 40 of them overlapping bundles |
| 3 outer instead of inner cycle in 6.3 | fails all 367 times it is used (one agent gets two bases) |
| 4 drop (E3): T need not be a claim | 1,946 failures: (V3) broken in P′, invalid splits, false commits |
| 5 drop (E4): no case 3 | 130 failures, all (V3) broken after 7.2, that is K_f ⊊ T as the author warned |
| 6 (extra) no commit for a hard T ⊆ Y in Step 2 | 1,264 invalid splits |
| 7 (extra) ignore b ∈ D in cases 5 and 6 | 10,191 failures, all of them assertions about the good b, not wrong final states |

## Not exercised

* A path with five or more legs before it closes.
* Case 2 reached on the second try of case 6 (pile {g₁}). The argument is the same as for case 2.
* Cases 1 and 3 on the second try: impossible, since |D| ≤ 1 there.
* The cycle of 6.3 with a released ℓ′. I think it cannot happen: n′ would already be on the path, and the path would have closed.
* Case 2 with an exit in S: impossible by 3.2.
* n > 10.
