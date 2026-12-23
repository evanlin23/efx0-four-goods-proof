# Referee report on combine/simplify2/ALGO_TARGET4.md (at f719af9)

Final verdict: **PASS WITH FIXES.** I found no gap that breaks Theorem 1. One lemma (6.4) is false as stated and needs one more hypothesis; the only places that use it already satisfy that hypothesis.

`PRE_OPEN_VERDICT.md` (commit 2b81b08109375f723406325a97e00408117ac277) was pushed before I opened the author's code, TESTS.md or STATUS.md. It has the lemma-by-lemma table and the full case counts. The only later change to it is a clearer phrase in the example of F1.
One AI session did this review. There is still no formal proof.

## Required fixes in the text

1. **L177-178, Lemma 6.4 (false as stated).** Add: "if β ∈ D_ℓ, then ℓ ∉ C". Otherwise the head takes a good from the cost of the commit of ℓ, and |C| falls, which outweighs the gain in −Λ. PRE_OPEN_VERDICT.md, F1, has an explicit state with n = 4 and 8 goods. At L193 add the reason why it holds there: ℓ is in S or soft. The proof of 7.1 (L201) needs the same restriction.
2. **L77, (E3).** Say that no new base has more than three goods; the proof of (V3) uses it.
3. **L135, Step 0.** Say why a commit is an arc: T_u has three goods, so its exit x has base {a_x}. Hence x ≠ u and x ∉ Q.
4. **L200, proof of 7.1.** Replace "since its leg is full". The leg of a committed main can be a cheap closing leg. The right reason is that its first arc is hard, so the leg is strict by 6.2 in all cases.
5. **L182.** "Take its leg, in full" should add "or cheaply, if it closes the path and its last giver is released", as in L204.

Optional: at L125 say that the shields are made one after another, and that alternative (b) of 4.2 uses the standing assumption. Delete 6.2(a), which is never cited. Drop 7.2 from the statement of 7.1. Cite remark (ii) at L210.

## The author's four attack points

* **(E3)/(E4) in 7.2:** correct. Case 3 covers every node that is on the path when T is chosen. For later fallers a good of K_f lies outside zone(v_i) ∪ Y_i, or left the pile earlier. 916,408 exchanges had a faller together with a triple; without case 3 the program finds K_f ⊊ T.
* **5.2:** correct. It follows from disjoint zones and costs once the arc meets the zone.
* **Inner cycle of 6.3:** correct. It was run 87,275 times as a proper part of the leg, and the outer version fails every time.
* **7.1:** correct with fixes 1 and 4.

The potential strictly increases in every case, given fix 1. The case list 1-6 is complete.

## Counts (my program `code/ref.cpp`, 0 failures in all correct runs)

| run | size |
|---|---|
| planted and mutated states, before opening | 11,357,199 states, 35,762,487 rounds |
| the same after two more planters were added | 5,718,678 states, 18,126,707 rounds |
| states aimed at case 2 on the second try | 242,607 states |
| random raw instances (ties, zeros, reduction) | 3,613,316 |
| `H3/data` | 81,173 instances × 30 random runs = 2,435,190 |
| Section 2 facts | 64,984 value vectors |

Cases (before opening): case 1: 1,088,146; case 2: 889,323; case 3: 376,370; case 4: 1,893,632; case 5: 5,285,522; case 6: 6,389,929 (|D| = 2: 750,999). 6.3 (h1) 1,367,807; 6.3 (h2) 632,529; 6.4 840,223; 7.2 7,113,842; 7.3 376,370. Later runs: 49,908 times a path with five or more legs.
On random and file instances Section 7 is rarely reached (for example 58 times case 6 in 3.6 million raw instances). The evidence for Section 7 comes from the planted states.

## Broken variants

All fail: no loading (16,672 failures), landings with K_j ⊆ Y not used at once (4,463), double landings (11,468 failures, 71 double landings), outer cycle (367 of 367 uses), no (E3) (1,946), no (E4) (130), no commit in Step 2 (1,264), no test of b ∈ D (10,191). Details are in PRE_OPEN_VERDICT.md and `code/broken_variants.txt`.
Two limits. The last variant is caught by assertions about the good b, not by a wrong final state. In the double-landing variant most failures are also assertions; 40 are overlapping bundles.

## Comparison with the author's program and tests

I read `algo.cpp`, TESTS.md and STATUS.md, rebuilt the program and ran it with new seeds: 0 failures (output below). `-DBROKEN=1` fails as claimed. I did not rerun the other controls or `restr.cpp`.

What the author's tests do not show:
1. **The order in case 6 is not that of the text.** The program replaces an arc with |D| = 2 *before* it tests case 3, and does not go back to cases 1 and 2 after a replacement. The text tests case 3 first and then restarts. Both orders seem valid, but the author's program tests a slightly different algorithm. Mine follows the text.
2. **C is empty in every planted or mutated state.** Commits appear only when the run itself makes them, so states with old commits are tested less. My runs plant commits: 1,657,017 were loaded in Step 0, and 85,044 plateau exchanges had C ≠ ∅. F1 was found by hand; the planted commits confirmed it.
3. **The hypotheses of the lemmas are mostly not checked.** The program checks the new state, the commits, the key and the split, and a few facts. It does not test (E1)-(E5), (S1)/(S2), 5.2, (I), disjoint regions or the statement of 7.1. TESTS.md should say so. My program asserts all of these.
4. **Three controls are missing:** no loading phase, double landings, and dropping (E3). Mine cover them.
5. Arcs are always those of the proof of 4.2. Mine takes any arc allowed by the definition about half the time.

STATUS.md is honest about what is not done. The statement there that no outside referee has read the text can now be updated.

## Never exercised

* Case 2 on the second try of case 6. It cannot happen when the arc comes from the proof of 4.2: with pile {g₁} a set T ⊋ B_e is the whole bundle, so it is not strictly inside it. Cases 1 and 3 on the second try are impossible because |D| ≤ 1.
* The cycle of 6.3 with a released ℓ′. I think this is impossible.
* Case 2 with an exit in S. Impossible by 3.2.
* The certified n = 6 instances of `efx/k4n6/`: the folder is not in this checkout.
* n > 10 in general (long planted paths have up to 12 agents).

## How much shorter could it be?

This is a judgement, not a result.
* **By editing only:** Sections 9 and 10 and the status text (about 700 words) are not part of the proof. Sections 1 to 8 (about 8,000 words) could lose perhaps 500 to 1,000 words: 6.2(a), half of 7.1, repeated arguments for (E4), and one common lemma "carry out a cycle of legs" for 5.1, 6.3, 7.2 and 7.3. That gives about 7,000 to 7,500 words.
* **With the same method** I do not see a version below about 6,500 words. The base types, 3.1, 4.1, 4.2, the loading, the release rule and case 3 are all needed: each broken variant fails.
* **A proof of 3,000 to 4,000 words** would need a new idea, for example a potential that makes case 3 or the release of costs unnecessary. I have none.

The fixes above add about 80 words.

## Output of the author's program with my seeds

```
algo fuzz 3 40 5551:            instances 598627 failures 0
algo fuzz 5 40 5552:            instances 573012 failures 0
algo full 9 30 5553:            instances 9480341 failures 0
-DBROKEN=1, algo fuzz 4 25 7:   instances 510328 failures 102
```
