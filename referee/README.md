# Referee reports

These are the reports on the written proof, `proof/ALGO_TARGET4.md`, and one on the paper. All four referees were AI sessions that did not write the proof. **There was no human referee, and the proof is not peer reviewed.**
Each folder has the final report and a first verdict (`PRE_OPEN_VERDICT.md`). The three referees of the written proof committed it before opening the author's program, tests and notes. The referee of the paper committed it before opening the notes on the paper and the earlier reports. The top of each file says what had not been opened. The files are unchanged copies.
They name branches, commits, line numbers, programs and logs of the private workspace. The referees' programs are not included.

| Referee | What was read | Commits, in this order | Verdict | Fixes asked for |
|---|---|---|---|---|
| [`SIMPLIFY2`](SIMPLIFY2/REFEREE_SIMPLIFY2.md) | the first version, f719af9c, by hand and with its own program | [pre-open](SIMPLIFY2/PRE_OPEN_VERDICT.md) 2b81b081, final 848b3d30 | PASS WITH FIXES | five required (R1 to R5) and some optional |
| [`S2FINAL`](S2FINAL/REFEREE_S2FINAL.md) | the fixed version, 94cadc18, by hand and with its own program | [pre-open](S2FINAL/PRE_OPEN_VERDICT.md) b19079fa, final 5f73f1bd | PASS | none required, four of wording |
| [`S2HAND`](S2HAND/REFEREE_S2HAND.md) | the fixed version, 94cadc18, by hand, with a script for facts about a single agent | [pre-open](S2HAND/PRE_OPEN_VERDICT.md) 90c77f6c, final c2a9c549 | PASS WITH FIXES | three required, of wording |
| [`S2HAND`, second report](S2HAND/DIFF_CHECK.md) | only the changes from 94cadc18 to version 7b4637e6c, by hand | 3ee1101b | PASS | none |
| [`S2HAND`, third report](S2HAND/D_ITEMS.md) | unclear places in version 7b4637e6c, listed while the paper was written, by hand | e0f1564b | no gap, PASS stands | replacement sentences recommended |
| [`S2HAND`, fourth report](S2HAND/D14_RECONCILE.md) | item D14 of the third report again, after the report on the paper | a8e2cd81c | no gap, PASS stands | withdraws step (4) and both replacement sentences of D14 and agrees with `PAPER` |
| [`S2HAND`, fifth report](S2HAND/DIFF_CHECK_FINAL.md) | only the changes from 7b4637e6c to version 93542a607, by hand | 6bc6edcc9 | PASS | none |
| [`PAPER`](PAPER/REFEREE_PAPER.md) | the paper at 7e4034c57, and version 7b4637e6c of the text in full, by hand. It ran the script of the paper and did not build the Lean proof | [pre-open](PAPER/PRE_OPEN_VERDICT.md) 681c40e85, final 76efc31b0 | ACCEPT WITH FIXES | eleven required and some optional, no error in the proof |
| [`PAPER`, second report](PAPER/DIFF_CHECK.md) | the changes of the paper from 7e4034c57 to bfdbe1013, and a comparison of the paper with version 93542a607 of the text | 6cc1030b6 | PASS | none required. All eleven fixes are in the paper and correct, and the paper matches the text |
| [`PAPER`, addendum to the second report](PAPER/DIFF_CHECK.md) | the last change of the text, one sentence in 7.1, from 93542a607 to the final text fcdf14d3d, and the same sentence in the paper, from bfdbe1013 to the final paper 5f737d5c7 | de1ab07b5 | PASS | none |

The pre-open verdict of `SIMPLIFY2` was changed once after it was committed, to make a phrase in the example of F1 clearer. The report says so. The others were not changed.

## Where the fixes are

The tags stand in the text of the proof at the changed place. [`../proof/CHANGES.md`](../proof/CHANGES.md) lists them all.

| Referee | Point | Tag | Place in the proof |
|---|---|---|---|
| `SIMPLIFY2` | 1. **Lemma 6.4 was false as stated.** If β is in the cost of ℓ, then ℓ must not be in C | R1 | 6.4, case 6 of Section 7, 7.1 |
| | 2. no new base has more than three goods | R2 | 3.1, (E3) |
| | 3. why a commit is an arc | R3 | Section 5, Step 0 |
| | 4. why a committed agent does not move | R4 | 7.1 |
| | 5. when the leg of a loaded main is full | R5 | Section 7, construction of the path |
| | optional points | Ro | 4.2, 6.2, 7.1, 7.2 |
| `S2FINAL` | 1. which agents on a leg are loaded | W7-a | 6.3, Section 5 |
| | 2. which pile the goods come from | W7H-1 | 7.1 |
| | 3. the last giver of a direct leg | W7-b | Section 7, Modes |
| | 4. the status sentence | W7-c | first paragraph |
| `S2HAND` | 1. one sentence was false as written, the same place as point 2 of `S2FINAL` | W7H-1 | 7.1 |
| | 2. the new base of a mover differs from its old one | W7H-2 | 3.1 |
| | 3. why E_x ≠ B_e | W7H-3 | 4.2 |
| `S2HAND`, later reports | missing reasons and unclear pointers, items D3 to D15 | H-D3 to H-D15 | Sections 2 to 8. D14 has the tag P-1 |
| | four points recommended in the first report | S2HAND-opt | 3.3, 6.2(b), 7.2 |
| `PAPER` | why the leg of a loaded main with a released last giver closes at its end | P-1 | Section 7, construction of the path, and 7.2 |
| | the state that shows why Lemma 6.4 needs its condition | P-6 | after 6.4 |
| | (E4) asks only that no edge K_f is strictly inside a base that stays the same | P-7 | 3.1 |
| | reasons and pointers | P-8 to P-11 | 6.3, 7.1, 5.2, 4.1(c) |
| `PAPER`, second report | "every receiver" was too wide and is now "a lazy receiver" | P-F4 | 7.1 |

P-7 is the only change after version 7b4637e6c that rewords a hypothesis of a lemma. The fifth report of `S2HAND` checks that the proof of 3.1 needs no more, and that the uses of 3.1 prove just this.
P-F4 corrects a sentence that came in with H-D11. The fifth report of `S2HAND` had passed it, and `PAPER` noticed it.
The other fixes of `PAPER` concern only the paper. The sentences that `S2HAND` proposed for D14 in its third report are withdrawn and not in the text.

## Where the reports differ

- `SIMPLIFY2` and `S2HAND` thought that the cycle at the end of 6.3 cannot occur with a released last giver. The program of `S2FINAL` met it twice. The text covers this case.
- `SIMPLIFY2` found that the author's program did not follow the order of the text in case 6, never planted old commits, and did not test the hypotheses of the lemmas. The program was changed, and `S2FINAL` read the new version in full and found no error.
- `S2HAND` and `PAPER` disagreed on the reason for D14. `S2HAND` had treated a case as possible that cannot occur. `PAPER` found this, and `S2HAND` checked the argument and withdrew its own.
- `S2HAND` did not read the author's program or tests, and it ran no test with more than one agent.
