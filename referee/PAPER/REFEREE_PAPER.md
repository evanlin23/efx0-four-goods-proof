# Referee report on `paper4/` — EFX₀ Allocations with at Most Four Relevant Goods

* Paper: `paper4/` at 7e4034c571ea25e18297aae5759efc8abe742844. Pages are those of `main.pdf` (37 pages; my rebuild with latexmk gives the same text as the committed PDF).
* Proof text: `combine/simplify2/ALGO_TARGET4.md` at 7b4637e6c909d8b2ebe5a4112975c9fb567375b4.
* `PRE_OPEN_VERDICT.md` (commit 681c40e8577af56e109e4e4b86800a45c1ac8d8f) was pushed before I opened `paper4/notes/` or the earlier reports. I have not edited it.
* One AI session did this review. Nothing here is a formal check of the paper's text.

## Verdict

**ACCEPT WITH FIXES.**

The proof in Sections 2–3 and Appendices A–G is complete and correct as far as I can tell, and it is the proof text almost word for word. The required fixes are a missing reason at one place of the construction, wrong or ambiguous pointers, broken cross-references, an incomplete sentence about the example, and missing pointers to the Lean sources and the script. None changes a statement that another lemma uses.

The verdict is the same as in the pre-open file. Opening the notes and the earlier reports added the items D3–D15 (required fixes 8–11 and the optional list) and changed nothing else.

## What was checked

| item | result |
|---|---|
| Faithfulness of Sections 2–3 and Appendices A–G to the text | Word-level comparison after removing tags and markup, plus a full read. Differences are listed below; none is mathematical. |
| Proof, read in full by hand | No error found. |
| Examples of the body and Appendix H | Recomputed by hand; correct, with one incomplete sentence (fix 4). |
| Lemma I.1 (real values) | Proved again; correct. |
| `examples/check_examples.py` | 0 failures, 128 s. Output equals `check_output.txt` except the six timing lines. All counts printed in Appendix I match. |
| Lean | I read the model, the statement and `DEVIATIONS.md` on efx-k4-lean (a2f346b0). The statement is Theorem 1.1 for natural-number values. I did not build it. |
| The AAMAS 2024 abstract discussed in the introduction | Read. The paper describes it correctly. |

### Differences between the paper and the text

1. Proofs of 1.1, 2.1, 2.2, 2.3, "regular states exist" and "chains end" moved to Appendix A (p. 13). The last two became Lemmas 3.9 and 3.11.
2. Added: Remark A.1 (perturbation 16·v + 2^j). Its proof is correct.
3. Added: connecting sentences in Section 3 (after Definitions 3.1, 3.5, 3.13) and "The first statement follows from the construction" in the proof of Lemma F.3.
4. Dropped: the tags, the status paragraph, and Sections 9–11 of the text. They are not part of the proof.
5. Changed: Remark E.6 (p. 25) drops the source of the state (fix 6).
6. Steps 0–2, the successor map and the construction are set as "Definition" with a "Proof".

### The closing leg of a loaded main (item D14 of the notes)

The construction says that if the last giver ℓ of a loaded main's leg is released, "the path closes with this leg by Remark F.2 (ii), and the leg is cheap". The notes ask what happens if that leg closes earlier, by landing on an agent p on the path, so that the released ℓ seems to be off the cycle.

**This situation cannot occur, and the rule of Lemma F.5 is right.** Let p be the first agent on the path on which the leg lands. The arc that lands on p belongs to the new main or to an agent that is not on the path, so it is on no earlier leg. By Lemma D.6 no earlier leg lands on p. So p is an earlier main, and it is soft and loaded. The rest of the closing leg after p is then exactly the leg of p, so ℓ is the last giver of the leg of p. That leg did not close the path, so ℓ was not released when it was taken, and by Remark F.2 (ii) ℓ was not released later. So ℓ is not released.

Two consequences:

* When the leg of a loaded main has a released last giver, it closes at its end, ℓ is on the cycle, and the leg is cheap. The paper's sentence is true.
* When a leg closes by landing on p, the leg of p is on the cycle and is full, with a last giver that is not released. "Cheap if its last giver is released, and otherwise full" then gives "full", which is the mode of the leg of p. The "Increase" part of Lemma F.5 proves exactly this.

The earlier hand referee (`referee/S2HAND/D_ITEMS.md`, D14) also found no gap, but its step 4 says that the arc of ℓ is not on the cycle and "nothing is needed from ℓ". That is not accurate: the arc of ℓ is on the cycle, as part of the leg of p, and is carried out in full. What saves the argument is that ℓ is not released. **The replacement sentence proposed there should not be used; use fix 1 below.**

The notes say that a test variant "closing leg full although its last giver is released" was not caught. This fits: such a leg is wrong only if a good of D_ℓ, back in the pile, is used by another arc of the cycle.

## Required fixes

1. **p. 25, Definition F.1, lines 4–6 (`app2-7.tex` 5–7).** Replace "In that case the path closes with this leg by Remark F.2 (ii), and the leg is cheap, as in Lemma F.5." by:

   > In that case the end of this leg is on the path by (I), so the path closes with this leg. It closes at its end and not by a landing. Indeed, let p be the first agent on the path on which the leg lands. The arc that lands on p is on no earlier leg, so by Lemma D.6 no earlier leg lands on p, and p is an earlier main. The rest of the leg after p is the leg of p. Its last giver was not released when the leg of p was taken, since that leg did not close the path, and not later, by Remark F.2 (ii). So a leg whose last giver is released lands on no agent on the path. Its last giver is on the cycle, and the leg is cheap, as in Lemma F.5.

   And on **p. 28, proof of Lemma F.5, first paragraph (`app2-7.tex` 119)**, after "The closing leg is cheap if its last giver is released, and otherwise full." add:

   > If the closing leg lands on p, only its part before p is carried out. What follows p is the leg of the main p, which is in the cycle. Its last giver is not released, as shown under "Increase" below, so it is full.

2. **p. 7, Section 4, first line (`sec-tour2.tex` 4).** "Appendices 2 to G contain all definitions and complete proofs" is wrong: 2 and 3 are sections. Write "Sections 2 and 3 and Appendices A to G contain all definitions and complete proofs." In **Table 2 (p. 7)** rename the column "appendix" to "section or appendix", and add A to the first two rows ("2, A" and "3, A").

3. **p. 31, Appendix G, line 3 (`app2-8.tex` 5).** "the easy cases of B.7" → "the easy cases of Lemma B.7".

4. **p. 33, after Table 4 (`app-rw2.tex` 60).** "Agent 0 has 7 = 4+3, so its subset sums are not distinct" names one tie of five. The classes in the third column for agents 2, 3 and 4 depend on ties as well. Replace the sentence by:

   > Five agents have ties between subset sums: agent 0 has 7 = 4+3, agent 2 has 9+5 = 8+6, agent 3 has 9+4 = 7+6, agent 4 has 9+2 = 8+3, and agent 5 has 8 = 5+3. So "mild" and "locked" are not defined for the values as given.

   The next sentence ("The entries in the third column … are those after the perturbation of Remark A.1 …") can stay. I checked the six classes for the perturbed values by hand.

5. **p. 34 and p. 35, Appendix I (`app-ver2.tex` 4 and 65).** The paper does not say where the Lean sources and the script are, or which version. A reader cannot check "no `sorry`" or run the script. Add after "The statement is `EFX.target4`.":

   > The sources are in the directory `lean4k/` of ⟨repository URL⟩ at commit ⟨hash⟩, and `check.sh` there builds the proof and prints the axioms.

   and after the first sentence of "The script":

   > It is in the same repository at commit ⟨hash⟩, with its stored output `examples/check_output.txt`.

   (The Lean head I read is efx-k4-lean at a2f346b0d19f7e4663d608a44dd7225ba4f8cb34.) If the sources are not public at submission, say so and call them supplementary material.

6. **p. 25, Remark E.6 (`app2-6.tex` 121).** "There is a state with n = 4 and 8 goods where this happens" gives no state and no source. Either delete the sentence or print the state:

   > For example, let agent 0 value the goods 0, 4, 5, 6 at 13, 6, 5, 4 and hold {0}; agent 1 value 0, 5, 1, 2 at 18, 12, 11, 3 and hold {1,2}; agent 2 value 3, 1, 6, 5 at 59, 37, 33, 19 and hold {3}; agent 3 value 3, 7, 6, 5 at 11, 5, 4, 3 and hold {5,6}, with the commit T = {4,5,6}, an edge of agent 0, and cost {4}. Agent 1 is the node of the good 0, and b of agent 0 is the good 4. The head gives {4} to agent 0 and {0} to agent 1. Then Φ and Σ are the same and the only commit is lost.

   (This is the state of the first referee. I checked the classes, the bases, the edge and the claim by hand.)

7. **p. 14, Lemma B.1, (E4) (`app2-3.tex` 14).** "is not strictly inside a new base, nor inside a base that stays the same" → "is not strictly inside a new base, nor strictly inside a base that stays the same". The proof needs and shows only the strict form, and the script reads it so (its choice R5).

8. **p. 24, proof of Lemma E.4, (E4) (`app2-6.tex` 100–103).** "None of these goods lies in a set T_i that is handed out, since regions are disjoint" does not cover a good h in Y or in the zone of an agent that is not loaded. Replace the sentence up to "where the head is not used." by:

   > None of these goods lies in a set T_i that is handed out. Such a T_i belongs to a loaded agent i on the leg that is not released. So T_i ⊆ region(i), the cost D_i does not meet Y, and region(i) is disjoint from region(ℓ′), from region(ℓ) and from the zones of all other agents. The set T_{ℓ′} is not handed out if ℓ′ is released, and T_ℓ is handed out only in the cycle, where the head is not used. The bases of the head have at most two goods, so they do not strictly contain K_f.

9. **p. 27, proof of Lemma F.4, last lines (`app2-7.tex` 108).** "as shown in Lemmas E.4 and F.5" points to lemmas that F.4 is not about. Write "as shown in the proof of Lemma E.4 for the head of Lemma E.5, and in the (E4) part of the proof of Lemma F.5 for the cheap legs of Lemma F.6".

10. **p. 21, proof of Lemma D.6 (`app2-5.tex` 83–84).** "It is used at once by Lemma E.4, which only needs arcs chosen before." Write "It is used at once, in Step 2 by Lemma E.4 (h1) and in Section F by case 1, which is Lemma E.4 (h1) again. Lemma E.4 uses the present lemma only for arcs chosen before this one."

11. **p. 18, Lemma C.2 (c) (`app2-4.tex` 29–30).** "of one of the two forms there" is ambiguous (root and path arc, or the two forms of a path arc). Write "and T = B_{q_k} or T = {h,g} with h ∈ B_{q_k} is an edge of m itself", and add to the proof: "For (c) the proof is the one for path arcs."

## Optional fixes

**Missing reasons in the proof (items D3, D5, D7, D8, D10–D13, D15 of the notes).** I checked each while reading; all hold. `referee/S2HAND/D_ITEMS.md` (branch efx-k4-ref-s2final-hand) has a correct sentence for each of them, and I recommend adding those, except for D14. The ones that help a reader most:

* p. 13, Lemma 3.11: why u_0 ∉ Q (a soft base has one good, and {c,d} of a mild agent is the base of Lemma 3.4 (c), not of (d)).
* p. 19, Lemma C.3: if K_j ≠ B_e lies strictly inside the bundle of e, then K_j has a good of Y, since |B_e| ≤ 2.
* p. 21 Step 2 (a) and p. 25 case (a): the agents that get goods of Y are not holders (as in Step 1).
* p. 25, Lemma E.5: (E1) for K_u going to J′.
* p. 26, case 6, case (a) for g₁: the path goes on with the arc A and D = {g₁, g₂}; g₂ is the good that ℓ holds if it is released.
* p. 27, Lemma F.4: a committed agent cannot be a receiver (in E.5 the receiver is not loaded; in F.6 a receiver is a main or v).
* p. 30, Lemma F.6: the agents of the chain other than v would get complete edges and rise by (P1); and (E2) for f.

**Body.**

* p. 1, abstract: "Such an agent envies a bundle only if the bundle contains its three other goods" → "Such an agent, when it holds its best good, envies a bundle only if …".
* p. 9, Section 4.2: "which is the only way to violate Lemma B.1" → "which would violate condition (E4) of Lemma B.1".
* p. 10, case 6 of the list: add "If the cost is empty, the leg is full and nobody is released."
* p. 10, Section 5.1: "settled for EFX₀ with at most two [13] and at most three [12] relevant goods" → add "in manuscripts of the author with Lean formalizations, which are not peer reviewed". Table 3 already says "GitHub".
* p. 2, footnote 1: "the search should be repeated before submission" is a note to the author and should go once that is done.

**Appendix I.**

* p. 34, list of differences, "Steps": add that Lean's form of Lemma E.5 is wider (the good of K may also lie in the zone of an agent of S or of an uncommitted agent of U). It is no. 11 of `DEVIATIONS.md` and is the only entry there that the paper omits.
* p. 34: `DEVIATIONS.md` compares Lean with the first version of the text (f719af9c). Say which version of the text the list in the paper refers to.
* p. 36, "What the script does not reach": an earlier referee's program reached the cycle of Lemma E.4 with a released last giver twice. If that is to be cited, cite it as outside evidence; the paper's own statement is correct as it stands.

**Form.**

* Definitions B.3, D.2, D.3 carry claims and are followed by "Proof". Lemma or "Step" environments would read better.
* References, entry 10: WINE 2024 with year 2026. Correct if the proceedings volume appeared in 2026; worth a look.

## Comparison with the notes and the earlier reports

* **`paper4/notes/TRANSCRIPTION_ISSUES_S2.md`.** Parts A and B are answered in the text that the paper transcribes; I agree with the verdicts in parts D and E. Of D3–D15, I class D4, D6, D9, D11 (second part) as required because the pointer or reason given is wrong or ambiguous, D14 as required with the new reason above, and the rest as optional.
* **First referee (efx-k4-ref-simplify2, 848b3d30).** Its five required fixes are all in the paper: Lemma E.5 with ℓ ∉ C, (E3) with at most three goods, Step 0, the reason in F.4, the mode of a loaded main's leg.
* **Second referee (efx-k4-ref-s2final, 5f73f1bd).** No required fix. Its optional wording is in the paper.
* **Hand referee (efx-k4-ref-s2final-hand, e0f1564b).** Its three required fixes are in the paper (F.4 "a pile of this round", B.1 "different from its old base", C.3 the reason for E_x ≠ B_e). I disagree with its text for D14, as explained above; we agree that there is no gap.
* **New here:** the reason for D14; fixes 2–7; the Lean and related-work checks.

## Limits

* I did not build or replay the Lean proof, so "no `sorry`, three axioms, replayed from a fresh copy" is taken from the sources and their README, not from a build of mine.
* I could not find the preprint cited for m ≤ n+4 (December 2026) by a title search, and did not check the two DOIs on p. 33. The row of Table 3 that rests on it is not used by the proof.
* I checked the entries of Table 3 against what I know of the cited papers and one web search each for three of them, not against the papers themselves, except the AAMAS 2024 abstract, which I read.
* I read the structure of the script, its raw EFX₀ check and the head of its independent checks, not all 2,481 lines. I did not write a second program.
* The remark on polynomial time (Remark G.1) is unchecked, as the paper says.
* One pass by hand. The places I am least sure of are the second bullet of (E3)/(E4) in Lemma F.5 and the list of movers in Lemma F.4; I found both correct.
