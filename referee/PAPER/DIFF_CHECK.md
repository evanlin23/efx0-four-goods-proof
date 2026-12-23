# Diff check of `paper4/`: 7e4034c57 → bfdbe1013

**Result: PASS.** All eleven required fixes are in, at the right places and correct. Every other change is wording, an added reason, related work, or a match to the final proof text. No step, case or hypothesis changed.

Checked: `git diff 7e4034c57 bfdbe1013 -- paper4/` without `paper4/long/` and `paper4/notes/` (17 files, 68 lines added, 57 removed), read in full as a word diff. Proof text: `combine/simplify2/ALGO_TARGET4.md` at 93542a607. One AI session.

## 1. The eleven required fixes

| no. | fix | where | status |
|---|---|---|---|
| 1 | reason why a leg with a released last giver closes at its end; and the added sentences in Lemma F.5 | `app2-7.tex` 7 and 119 | in, correct. The added "(it is soft, so it is loaded)" is right. |
| 2 | "Sections 2 and 3 and Appendices A to G"; Table 2 column | `sec-tour2.tex` 4, 7–14 | in. Renders as "2, A" and "3, A". |
| 3 | "Lemma B.7" | `app2-8.tex` 5 | in |
| 4 | the five ties in the example | `app-rw2.tex` 60 | in, numbers correct |
| 5 | where the Lean sources and the script are | `app-ver2.tex` 4, 65 | in (see note a) |
| 6 | the state in Remark E.6 | `app2-6.tex` 121 | in, same state as checked before |
| 7 | (E4) "nor strictly inside" | `app2-3.tex` 14 | in |
| 8 | Lemma E.4 (E4), reason replaced | `app2-6.tex` 101–102 | in, correct |
| 9 | Lemma F.4 pointer | `app2-7.tex` 108 | in |
| 10 | Lemma D.6 pointer | `app2-5.tex` 83–84 | in |
| 11 | Lemma C.2 (c) | `app2-4.tex` 30, 42 | in. The added "Then D = {g}" is right. |

## 2. The other changes

All are added reasons or wording, and each holds:

* Lemma B.1 "Regular": the two cases written out.
* Lemma B.4: T₀ is now minimal among the edges of all agents that lie in T. This is what the proof uses. The added sentence on a free x is right.
* Lemma C.3: why the shield is always possible unless K_j = B_e.
* Step 2 case (a), construction case (a): why the receivers are not holders.
* Lemma E.2 (b): "the exit z_t before the end"; the added paragraph for a cycle of several legs is correct (x and s(x) are neither fallers nor receivers).
* Lemma E.4 (E3): pointer to Lemma B.2. Lemma E.5: (E1) written out.
* Case 6, case (a) for g₁: how the path goes on.
* Lemma F.4: why a committed agent cannot be a receiver (see note b).
* Lemma F.5: legs share no agent of U (pointer to Lemma F.3); the reason for k ≥ i.
* Lemma F.6: (E2) for f; the chain agents rise by (P1).
* Appendix G: Φ ≤ n. Appendix A: the note in (P2); why u₀ ∉ Q. Definition 3.12: whose edge a commit is.
* Body: abstract ("when it holds its best good"), Section 4.2 ("would violate condition (E4)"), case 6 of the list (empty cost), Appendix I (Lean's wider form of Lemma E.5; "for the text of this paper").

**Match to 93542a607.** I ran the same word-level comparison as in the first report, now between the final text and the paper at bfdbe1013. The only differences left are the ones listed in the first report (proofs moved to Appendix A, lemma headings, connecting sentences, Remark A.1). Every sentence changed in the appendices is in the final text in the same words.

## 3. Related work

* **Amanatidis et al., TCS 2021 (arXiv 2001.09838), Proposition 2.3.** I had the arXiv version read. The proposition reduces EFX₀ to EFX for k-value instances by replacing zeros with a small ε. The paper's sentence ("It replaces zeros by small positive values [Proposition 2.3, for instances with a bounded number of different values]. This makes every good relevant for every agent, so the perturbed instance leaves the class.") is accurate.
* **Kaviani et al. (WINE 2024, arXiv 2407.05139).** The abstract states EF2X allocations, and EFX allocations with at most ⌊n/2⌋−1 discarded goods, when any two agents share at most one relevant good. The new sentence in Section 5.1 says this, and "not comparable" is fair. Their EFX removes any good.
* **Novelty sentence.** "A literature search did not find the statement of Theorem 1.1 elsewhere", with the footnote on what was searched, claims no more than is known. The note to the author is gone from the footnote.
* "settled" is removed, and the two earlier results are marked as the author's own manuscripts, not peer reviewed.

## 4. Script and build

* `examples/check_examples.py` at bfdbe1013: **0 failures**, 177 s. The output equals `check_output.txt` except timing lines.
* The paper builds with latexmk: 39 pages, no undefined references, and the same text as the committed `main.pdf`.
* The page ranges in `README.md` are right, except that Appendices H and I start on pages 33 and 35; "33 to 39" for both together is correct.

## Notes (none blocks the PASS)

a. **Repository pointer not verified.** Appendix I now names `https://github.com/evanlin23/efx0-four-goods-proof`, tag `v1.0.0`, with `lean/` and `paper/examples/check_examples.py`. I have no access to that repository, so I did not check that it exists, that the tag is there, or that the directory names match. Check this before the paper goes out.

b. **Lemma F.4, optional wording.** "In Lemma F.6 every receiver is on the path and is a main (a lazy agent is not landed on), or is v" is meant for committed, hence lazy, receivers. As written it is not true of p when p is a soft agent that a leg landed on. Suggested: "In Lemma F.6 a lazy receiver is a main (a lazy agent is not landed on), or is v, which is not loaded." The same sentence is in the proof text.

## Limits

As in the first report: the Lean proof was not built, and the preprint cited for m ≤ n+4 was not found. For the two papers of section 3 I relied on a reading of the arXiv versions, with the proposition and the abstract quoted in pieces, not on the journal versions.

## Addendum: the sentence in Lemma F.4 (tag P-F4)

**Result: PASS.**

* **Proof text**, efx-k4-simplify2, 68c38bc6c → fcdf14d3d: one sentence of 7.1 changed, plus one row in `CHANGES.md`. Nothing else.
* **Paper**, efx-k4-paper, bfdbe1013 → 5f737d5c7: the same sentence in Lemma F.4 (`app2-7.tex` 98). The other changes are two timing lines of `check_output.txt`, one line in `notes/`, and the PDF. Nothing else.
* The two sentences agree word for word: "In 7.3 a lazy receiver is a main (a lazy agent is not landed on), or is v, which is not loaded."
* **The sentence is right in context.** It is used for a committed agent u, which is lazy. In the exchange of 7.3 the receivers are the mains on the cycle, the agent p, and v. A lazy p was not landed on, so it is a main. The agent v is not loaded, so it is not committed. So a committed u gets a new base only as a main, with its whole leg, and the next sentences apply as before.
* The committed `main.pdf` at 5f737d5c7 has the new sentence and 39 pages. I did not rebuild it or rerun the script for this one-sentence change.
