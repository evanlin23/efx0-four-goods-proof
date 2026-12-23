# Pre-open verdict on `paper4/` (EFX₀ with at most four relevant goods)

Written before opening `paper4/notes/` or any earlier referee report.

* Paper: `paper4/` at 7e4034c571ea25e18297aae5759efc8abe742844 (branch efx-k4-paper).
* Proof text compared: `combine/simplify2/ALGO_TARGET4.md` at 7b4637e6c909d8b2ebe5a4112975c9fb567375b4.
* Page numbers are those of `main.pdf` (37 pages), which I rebuilt with latexmk; the rebuilt text is identical to the committed PDF.

## Verdict

**ACCEPT WITH FIXES.** I found no mathematical error and no gap in the proof as the paper prints it. The fixes are about presentation, cross-references, and a few sentences that say slightly more or less than what is shown.

## What I did

1. Read the proof text (Sections 1–8) and then the paper's Sections 2–3 and Appendices A–G in full, checking each step by hand.
2. Compared the two word by word with a normalizing script (tags and markup removed).
3. Recomputed the examples of the body and Appendix H by hand.
4. Proved Lemma I.1 (real values) myself.
5. Ran `examples/check_examples.py`: 0 failures in 128 s; output equal to `check_output.txt` except the six timing lines.
6. Read the Lean model and statement on branch efx-k4-lean (a2f346b0) and its `DEVIATIONS.md`. I did not build the Lean proof.
7. Read the AAMAS 2024 extended abstract that the introduction discusses.

## Findings

### 1. Faithfulness

Appendices B–G and Sections 2–3 are the proof text almost verbatim. Differences, none of which changes the mathematics:

* The proofs of 1.1, 2.1, 2.2, 2.3, "regular states exist" and "chains end" are moved to Appendix A (p. 13). The last two become Lemmas 3.9 and 3.11.
* Added: Remark A.1 (explicit perturbation 16·v + 2^j), with a correct proof.
* Added: connecting sentences in Section 3, and the first sentence of the proof of Lemma F.3.
* Dropped: the reference tags, and Sections 9–11 of the text (premises, comparison, possible simplifications), which are not part of the proof.
* Changed: Remark E.6 (p. 25) says "There is a state with n = 4 and 8 goods where this happens" where the text names the referee and a command that runs it. The paper gives neither the state nor a pointer.
* Steps 0–2, the successor map and the construction are set as "Definition" followed by "Proof".

### 2. Correctness

I checked every lemma. Points I looked at hardest, all of which hold:

* **Lemma B.1 (exchanges).** The (V3) argument covers a non-mover with an edge inside a new three-good base, and the equality case leads to the excluded move {c,d} → {b}.
* **Lemma C.3 (placement).** The shields, the maximal g-paths and the case x = m are right. The exception in (b) never occurs where the lemma is used, because N ≠ ∅ only for agents with one good.
* **Lemma E.4 (6.3).** The claim "a released last giver is in S" follows from (I) and uniqueness of landings. The cycle case and (E4) are right.
* **Lemma E.5 (6.4) and F.4 (7.1).** The condition ℓ ∉ C is used exactly where needed.
* **The construction and Lemma F.5 (7.2).** See the next paragraph.
* **Lemma F.6 (7.3).** The choice of p as the last node handles the other fallers; e(v) = v and the claim on f are right.
* **Termination.** Each main is new, and the key is bounded.

**The closing leg of a loaded main (the point I was asked to check).** The construction (p. 25) says that if the last giver ℓ of a loaded main's leg is released, the path closes with this leg and the leg is cheap. The worry is a leg that closes earlier, by landing on an agent p on the path, so that ℓ is not on the cycle. This cannot happen with ℓ released. By Lemma D.6 the agent p is landed on by no other leg, so p is an earlier main. The rest of the closing leg after p is then the leg of p itself, so ℓ is the last giver of the leg of p. That leg did not close the path, so by (I) ℓ was not released then, and by Remark F.2 (ii) not later. So when a leg closes by landing, the last giver beyond p is never released, the leg of p is full, and the rule "cheap if its last giver is released, otherwise full" in Lemma F.5 gives the right mode in every case. The paper proves this in the "Increase" part of F.5 but does not say it at the construction. A sentence there would help (optional fix).

### 3. The body

* Theorem 1.1 is stated exactly.
* Introduction example (8, 4, 3, 2 and a zero good): correct.
* The description of the AAMAS 2024 abstract is accurate: its EFX removes only positively valued goods, it gives a sketch, it states polynomial time, and it gives goods valued by nobody to an arbitrary agent.
* No unsupported "first" claim. The review-status sentences are honest.
* Abstract: "Such an agent envies a bundle only if …" holds for an agent that holds its best good; the sentence omits this.
* Section 4, p. 7 line 1: "Appendices 2 to G" (Sections 2 and 3 are not appendices). Table 2 has the same in its "appendix" column.
* Section 4.3 case 6 (p. 10) omits that with an empty cost the leg is full and nobody is released.
* Section 4.2 (p. 9): "which is the only way to violate Lemma B.1" is stronger than what is shown.
* Related work: the results on two and three relevant goods are the author's own unrefereed GitHub manuscripts. "settled" (p. 10) should say so.

### 4. Appendices H and I

* Table 4 and the allocation: correct, complete and EFX₀ (checked by hand).
* p. 33: "Agent 0 has 7 = 4 + 3" is true, but agents 2, 3, 4 and 5 also have ties (9+5 = 8+6, 9+4 = 7+6, 9+2 = 8+3, 8 = 5+3), and the classes "locked", "neither", "neither", "mild" of the third column depend on how the perturbation breaks them.
* Lemma I.1: correct.
* The Lean statement matches Theorem 1.1 for natural-number values (total owner map, EFX₀ with every good, n > 0). The list of differences matches `DEVIATIONS.md`, except that the wider form of 6.4 in Lean (no. 11 there) is not listed. The paper does not say where the Lean sources or the script can be found.
* The counts of the script in Appendix I all match the output.

### 5. Writing

* p. 31: "the easy cases of B.7" lacks "Lemma".
* p. 14, (E4): "nor inside a base that stays the same" should read "nor strictly inside" (the script's reading R5, and what the proofs show).
* Forward references (Step 2 uses E.4; D.6 uses E.4; E.5 uses F.4; (I) is proved in F.2) are announced and are not circular.

## Limits

* I did not build or replay the Lean proof.
* I could not find the December 2026 preprint cited for m ≤ n + 4, nor the two DOIs of Appendix H.
* I read the script's structure and its raw checks, not all 2,481 lines.
* One reader, one pass by hand; no machine check of the paper's own text.
