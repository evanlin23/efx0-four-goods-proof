# Referee report on the final text of ALGO_TARGET4.md (commit 94cadc18)

**Final verdict: PASS. Required fixes: none.**

I found no gap in the changed parts or in the rest of the proof. The verdict is the same as in `PRE_OPEN_VERDICT.md` (commit b19079faef7fd81bd51fef1adee29271892018f5), which has the table per changed item, all counts and my broken variants. That file has not been edited since. The review was done by one AI session. There is still no finished formal proof.

**Two corrections to the pre-open file.**
* The count of 6.4 "on the side" should be 236,847. The number there, 202,949, leaves out the 33,898 tests with old commits.
* The rate "1 to 4 restarts per 1.5 million attempts" holds for the last versions of my planter. An earlier version gave 30 in 3 million.

## The earlier referee's fixes

All five are in the text and correct: 6.4 with ℓ ∉ C (lines 180, 197, 203), (E3) with at most three goods (line 79), why a commit is an arc (line 137), why committed agents do not move (line 204), and the mode of a loaded main's leg (line 186).

On the earlier referee's state for 6.4 (n = 4, 8 goods) my program gives 0 failures in 2,000 runs. If 6.4 is tried without the restriction, all 259 tries lose the commit.

## Optional wording

None of these affects correctness.

1. **Line 170 (6.3).** "All agents on the leg of u are loaded" should exclude the end n′, which may be unloaded in Step 2, and frozen agents.
2. **Line 205 (7.1).** "Come from Y" should say "from a pile Y of the path". Costs of earlier lazy mains have already left the current pile.
3. **Line 201 (Modes).** Say that the last giver of a direct leg is its main, which is never released.
4. **Line 3.** Update the status sentence after this check.

## Comparison with the author's program

I read `combine/simplify2/code/algo.cpp` in full and rebuilt it. It follows the text, including the order of cases 1 to 6 and the restart in case 6. It now also checks the hypotheses of 3.1, 5.2, (I) and the movers of 7.1. These were the main points missing in the first version. I found no error in it.

| difference | effect |
|---|---|
| It counts agents that are not mild in Φ as a constant. | none |
| It does not assert the hypotheses of 6.3 (h2) and 6.4: u not on the path, a good of K_{z_t} in Y or an unloaded zone, ℓ ∉ C. It does check their results, with (E4), commits and key. | small; my program checks 6.3 and 6.4 wherever their hypotheses hold |
| The successor of a frozen agent is the first candidate, not a random one. | small; mine is random |

`TESTS.md` and `STATUS.md` agree with what I saw. They name the main limits, including that control 6 is weak.

## Reruns with new seeds

Logs: `code/other/`, `code/counts_post.txt`.

| program | run | size | failures |
|---|---|---|---|
| author | fuzz, 3 runs of 50 s | 1,552,667 instances | 0 |
| author | end to end (`full`) | 7,931,495 instances | 0 |
| author | random (`gen`) | 1,511,704 instances | 0 |
| author | state of 6.4 (`f1`) | 1,000 runs | 0 (with control 9: 1,000) |
| earlier referee | fuzz, 2 runs of 40 s | 1,461,016 states, 4,624,444 rounds | 0 |
| earlier referee | aimed at case 6 with two cost goods | 377,860 states | 0 |
| earlier referee | raw | 1,664,492 rounds | 0 |
| mine | 9 new seeds | 206,399 planted, 1,328,322 mutated, 1,500,000 raw; 10,369,409 rounds | 0 |

The earlier referee's program was written for the first version of the text. It still applies, because the fixes changed statements and reasons, not the steps it runs.

**The author's twelve controls**, 20 s each with a new seed: eleven fail as claimed. Control 6 (g₁ held without the test) gave no failure in that time. In three runs of 55 s it gave 9 failures in 1,998,070 instances, all wrong splits. My own version of the same error (variant 2) also fails rarely, 2 times, so this restart is needed but seldom matters.

`code/ref_post.cpp` is my program with three more counters and the state of 6.4 added after opening. `code/ref.cpp` is unchanged.

## What the new runs add

* The cycle of 6.3 with a **released** last giver does occur (2 times). The earlier referee thought it was impossible. The text covers it: the giver is then in S, the leg is cheap, and it is strict by 6.2 (b).
* 7.3 with an unchanged (Φ, Σ) and old commits occurred 33,990 times over both batches. The new commit and the old ones were always valid.

## What I could not check

* **Case 2 after the restart in case 6** never occurred in any run whose counters show it. The argument for it is the same as on the first try, and I checked it by hand.
* Counts of rare branches come from mutated states, which are strongly related. Raw random instances seldom reach Section 7.
* My planted states have at most 18 agents and 62 goods, and they need not be reachable from a greedy start.
* I did not run the files in `H3/data`, the n = 6 certification instances or `restr.cpp`.
* I did not check the remark on polynomial time (Section 8), the comparison in Section 10 or the simplifications in Section 11. None of them is part of the proof.
* I did not compare the text with the Lean work or with the paper session's list of items.
