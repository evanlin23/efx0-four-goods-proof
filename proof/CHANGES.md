# Changes from f719af9c to the frozen version

Sources: the referee report (`efx-k4-ref-simplify2`, 848b3d30), the paper session's list `TRANSCRIPTION_ISSUES_S2.md` (`efx-k4-paper`, 17e60ef6), and `lean4k/DEVIATIONS.md` (`efx-k4-lean`, 3deb10fa and 103cfecb). The tags stand in square brackets in `ALGO_TARGET4.md` at the changed place. Sentences without a tag nearby are as before, so `git diff f719af9c -- combine/simplify2/ALGO_TARGET4.md` shows everything.

**One statement was false:** Lemma 6.4 for β in the cost of a committed agent. **No other statement was found to be false in this round.** The new arguments are mine and have not been refereed.

## Required fixes of the referee

| tag | place | change |
|---|---|---|
| R1 | 6.4, case 6, 7.1 | 6.4 supposes ℓ ∉ C if β ∈ D_ℓ. Case 6 says why this holds there. 7.1 has the same restriction |
| R2 | 3.1 (E3) | no new base has more than three goods |
| R3 | Step 0 | why a commit is an arc |
| R4 | 7.1 | why a committed agent does not move: its first arc is hard, so its leg is strict by 6.2 |
| R5 | 7, construction | the leg of a loaded main is full, except if its last giver is released |

Optional ones (Ro): shields one after another. The standing assumption in 4.2; old 6.2(a) deleted, so **old 6.2(b), (c) are now 6.2(a), (b)**; 7.2 dropped from 7.1; remark (ii) cited at the end of 7.2.

## Items A of the paper session

| tag | change |
|---|---|
| A1 | chains and e(u) are defined in Section 2 for every regular state, with a proof that they end which uses no "no improvement". They are named u_0, u_1, … now. Step 2, 7.1 and 7.3 say why chains and commits stay in the new state |
| A2 | see R5 and R4 |
| A3 | see R1. (h2) of 6.3 is not restricted, since 6.3 always raises (Φ,Σ) |
| A4 | see R2, and "no edge has four goods" after 2.2 |
| A5 | 6.3 names the agents that must be loaded. In Step 2 the path is empty and nobody is released. (I) points to its proof. 6.1 no longer uses 5.2, so there is no circle |
| A6 | 6.3 shows that the cycle alone is an exchange, and that nobody gets two bases or uses β twice |
| A7 | 7.2: D_i is in none of the piles Y_k; which costs are used; why T is a hard root arc; why k ≥ i and k > i |
| A8 | 7.3: own check of 3.1, why e(v) = v, the contradiction for x |
| A9 | case 6: either good can be g₁; the new arc is an arc in the full pile, and cases 1 to 6 use the full pile; why the leg is not simply full; why g₁ stays harmless (remark iii) |
| A10 | 4.2: order of the shields, bundles after the shields, why the g-path was not maximal; 4.1(c) covers x = m |

## Items B

Every item B1 to B53 has its tag in the text, except those that are the same as another item: B9 = A1, B13 = A4, B27 = R3, B32 = A5, B42 = A2, B45 = A9. B53 (the remark on O(n⁴)) is unchanged: it is still unchecked and not needed.

## Lean

Followed where it fixes a statement: chains in every state, no edge with four goods, claims for bases with three goods, 6.4 without costs of C. The Lean proof's simplifications are listed in Section 11 and are **not** used.

## Program

* The cases of Section 7 are tested in the order of the text. In case 6 with |D| = 2 case 3 comes first, and after a replacement all cases are tested again from case 1. Before, the replacement came first and there was no restart.
* Planted and mutated states get random old commits.
* About half the time the arc is any arc of the definition, not only one from the proof of 4.2.
* The hypotheses of the lemmas are asserted (list in `TESTS.md`).
* Four new controls (9 to 12), among them 6.4 as it was first stated, and the referee's state (`algo f1`).

## Style

New sentences follow the rule on colons, semicolons and dashes as far as formulas and lists allow. Old sentences were not rewritten, to keep the diff small.

# Last wording changes, after 94cadc18

Sources: the two referee reports on 94cadc18 (W7: `efx-k4-ref-s2final`, 5f73f1bd, verdict pass; W7H: `efx-k4-ref-s2final-hand`, c2a9c549, verdict pass with fixes) and part D of the paper session's list (`efx-k4-paper`, 1ccd9011). Only reasons and wording changed. No step, no case and no line of the program changed.

| tag | place | change |
|---|---|---|
| W7H-1 | 7.1 | the used goods of J were in some pile of this round after Step 0, present or earlier, and no such pile contains a cost of C. The old sentence named only the present pile Y and was false as written. The same in the sentences on x and on fallers |
| W7H-2 | 3.1 | the new base of a mover differs from its old one |
| W7H-3 | 4.2 | why E_x ≠ B_e |
| W7-a | 6.3, Step 2 | which agents on the leg must be loaded: those of S ∪ U whose arcs belong to it, not the end and not frozen agents |
| W7-b | 7, Modes | the last giver of a direct leg is its main |
| W7-c | status | the status sentence, also in `STATUS.md` |
| P-D2 | 2, Chains | the order of the agents is the same in all states |
| B6 | 2, scale | why φ exists |
| B23 | 4.1 | which hypotheses of 3.1 the chain and the path meet |
| B40 | 6.3 | (E5) for an exit z_t in the middle of a leg with U_t = ∅ |
| B49 | 7.1 | an agent that does not move keeps its edges |

The word counts in Section 10 and in `STATUS.md` are corrected too.

# Wording changes for the release, after 7b4637e6

Sources: H = `efx-k4-ref-s2final-hand` (`D_ITEMS.md` at e0f1564b, `D14_RECONCILE.md` at a8e2cd81, `REFEREE_S2HAND.md` and its pre-open file), P = `efx-k4-ref-paper` at 76efc31b (`REFEREE_PAPER.md`, in the paper's numbering). Only reasons, pointers and wording changed. No step, no case and no line of the program changed.

| tag | place | change |
|---|---|---|
| status | top | Lean proof for natural-number values and how it relates to this text; AI-assisted referees, no human referee, not peer reviewed. It replaces the sentence of W7-c |
| P-1 (= D14) | 7, construction; 7.2 | why the leg of a loaded main with a released last giver closes at its end and not by a landing; the mode when the closing leg lands on p. The first sentences of H for D14 were withdrawn by H and are not used |
| P-6 | after 6.4 | the referee's state is printed |
| P-7 | 3.1 (E4) | "nor strictly inside a base that stays the same". The word "strictly" was missing in the second half. The proofs that use 3.1 show, and the program checks, the strict form, and the proof of 3.1 needs only this |
| H-D3 | 2, Chains | why u_0 ∉ Q |
| H-D4, P-11 | 4.1(c) | which two forms are meant, and the proof of (c) |
| H-D5 | 4.2 | why a shield is always possible except if K_j = B_e |
| H-D6, P-8 | 6.3 (E3), (E4) | the reason also covers goods in Y and in zones of agents that are not loaded; Lemma 3.2 named for e(i) |
| H-D7 | 6.2(b) | also true inside a cycle of several legs |
| H-D8 | 6.4 | (E1) and the other conditions |
| H-D9, P-10 | 5.2 | where a landing with K_j ⊆ Y is used, and why there is no circle |
| H-D10 | Step 2 (a), 7 (a) | the agents that get goods of Y are not holders |
| H-D11, P-9 | 7.1 | a committed agent is no receiver; exact pointers to 6.3 and 7.2 |
| H-D12 | 7.3 | why e(v) = v; (E2) for f |
| H-D13 | case 6 | how the path goes on when g₁ is held |
| H-D15a, b, c, d, f | 3.1, 3.3, 2.3, 2, 8 | small missing reasons. D15e was done by W7H-3 |
| S2HAND-opt | 3.3, 6.2(b), 7.2 (twice) | the four recommended wording points |
| P-F4 | 7.1 | "every receiver" in 7.3 became "a lazy receiver", since a landed soft agent p can also receive (diff check of the paper referee) |

Section 10 has the new word count.
