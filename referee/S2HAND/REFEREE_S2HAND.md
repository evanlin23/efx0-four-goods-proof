# Referee report (hand reading): combine/simplify2/ALGO_TARGET4.md @ 94cadc18

**Final verdict: PASS WITH FIXES.** I found no mathematical gap in Sections 1–8. The three required fixes are corrections of wording; none changes the argument. One AI session did this review, by hand. There is still no formal proof.

`PRE_OPEN_VERDICT.md` (commit 90c77f6c865bd6c4c768251a9ee35f875205e1c3) was pushed before I opened `CHANGES.md` or the earlier report, and has the table with one row per lemma, step and case. I have not edited it since. I did not read or run the author's program, `TESTS.md` or `STATUS.md` at any point; this report says nothing about them.

## Required fixes (unchanged from the pre-open file)

1. **Lemma 7.1, line 205.** "Goods that leave J come from Y, or from costs of loaded agents that are not in C" is not true as written. In the exchange of 7.3 the cycle can also carry out an earlier case-6 arc of an unloaded main (for example a landing with one cost good), and its cost lies in an *earlier* pile, not in the present Y. The same applies to the next sentence ("all goods that move come from …") and to "in Y" in the sentence on fallers. What the proof needs is true: every such good was in a pile of this round, and no pile ever contains a cost of C, because agents of C are never released. Replace "Y" by "a pile of this round (present or earlier)" and add that reason.
2. **Lemma 3.1, line 76.** Say that a mover gets a base different from its old one. The (V3) proof ends with "As o moved, B_o = K_o".
3. **Lemma 4.2, line 131.** Give the reason for "E_x ≠ B_e": e is the end of the chain (m ∈ U), or |B_e| = 1 (m ∈ S).

Recommended only: the four small wording points listed in the pre-open file (3.3 "minimal", 6.2(b) "end", 7.2 goods used once, 7.2 the step "k ≥ i").

## Comparison with the earlier referee (efx-k4-ref-simplify2 @ 848b3d30, on version f719af9)

| earlier required fix | in this version | my reading |
|---|---|---|
| 1. 6.4 needs "if β ∈ D_ℓ then ℓ ∉ C"; reason at case 6; same in 7.1 | done [R1] (lines 180–182, 197, 203) | Correct and sufficient. I checked the earlier referee's state (n = 4, 8 goods) by hand: agent 0 is z_0, agent 1 is its lazy node, the commit {4,5,6} of agent 3 has exit agent 0 and cost {4} = {b of agent 0}; the head destroys the commit. The restriction is used twice in 7.1 (D_u ⊆ J′, and the good of K_f in region(ℓ) is outside region(u)). Both calls of 6.4 satisfy it: case 5 has β ∈ Y, case 6 shows ℓ ∈ S or soft. 6.3 (h2) needs no restriction, since it is strict and C′ = ∅. |
| 2. (E3): no new base with more than three goods | done [R2] (line 79) | Correct; the (V3) proof now has \|T\| = 3. |
| 3. Step 0: why a commit is an arc | done [R3] (line 137) | Correct. |
| 4. 7.1: why a committed agent does not move | done [R4] (line 204) | Correct: first arc hard, so last giver is u (never released, full leg) or in S; strict by 6.2 either way. |
| 5. loaded main: full, except released last giver | done [R5] (line 186) | Correct, agrees with 7.2. |

The earlier optional points (shields one after another, standing assumption in 4.2, 6.2 renumbered, 7.2 dropped from 7.1, remark (ii) cited) are also in the text.

**Where we agree.** Same verdict. Same judgement on the four places the author names (7.2 (E3)/(E4), 5.2, the cycle of 6.3, 7.1), on the case list 1–6 and on the potential. Like the earlier referee I think the cycle of 6.3 with a released ℓ′ cannot occur (by (I) its end would be on the path, against (h2), or K_u would meet a zone, against (h1)); the text handles it anyway.

**What is new here.**
* The earlier report did not notice the 7.1 sentence of fix 1 above. It quoted that sentence only for the failure with ℓ ∈ C.
* `CHANGES.md` says the new arguments (A1–A10, B1–B53) were not refereed. I read all of them as part of the text and found them correct. In particular: chains end in every regular state [A1] (injectivity of u_i ↦ u_{i+1}, no use of "no improvement"); Step 2, old commits stay [A1, B31]; the cycle of 6.3 alone is an exchange and β is not used twice [A6]; 7.2 (E4) with "k ≥ i" and "k > i" [A7]; 7.3 with e(v) = v and the contradiction for x [A8]; case 6 with two cost goods, including that the replaced arc is an arc in the full pile and that g₁ stays harmless [A9]; 4.2 with shields in order [A10].
* `CHANGES.md` states that only 6.4 was false. I agree for the mathematics; the 7.1 sentence is a second statement that is false as written, but only in its wording.

**What this review does not have.** The earlier referee wrote a program and ran millions of planted states. I ran no multi-agent test. My script `check_single_agent.py` covers only Section 2 and 3.4(a),(b) (134,621 value vectors, no failure). So for Sections 3–8 this report adds an independent hand reading, not independent computation.

## Places I am least sure of

As in the pre-open file: (1) 7.2 (E4), second bullet (line 213); (2) 7.1 applied to 7.3, the list of movers in a plateau (line 204); (3) goods used once after a release (lines 197, 209); (4) 6.3, "ℓ′ released ⇒ ℓ′ ∈ S" (line 174); (5) 3.1 (V3) with a claim (line 86); (6) the 4.1 cascade (line 124). I found each of them correct.
