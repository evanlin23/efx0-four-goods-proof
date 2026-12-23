# Tests

    python3 check_all.py

The script builds 14 programs in a temporary folder, runs all checks and prints one line for each. It needs g++ with C++17 and Python 3.8 or later. With the default options it takes about three minutes on 2 cores.
`--jobs N` sets how many programs run at the same time. `--scale X` makes the random runs X times as long.
The exit status is 0 if and only if every check passes and every broken control is caught. `check_output.txt` is a recorded run from a clean checkout.
All arithmetic is in exact integers. The seeds are fixed, but the runs stop after a fixed time, so the counts depend on the machine.

| File | What |
|---|---|
| `code/algo.cpp` | the author's program. It runs the written proof as an algorithm, in the order of its cases |
| `code/out/` | the logs of the author's long runs, made for version 93542a607 of the text. The final text differs from it in one sentence, and the program is the same |
| `TESTS.md` | the author's notes on these runs, unchanged. The runs with `algo file` need data files (`H3/data`) that are not shipped, so they cannot be repeated from this repository |
| `efx_bf.cpp` | a brute-force search by an earlier referee, independent of the proof |
| `check_all.py`, `check_output.txt` | the script and its recorded output |

## What the checks do

- **Brute force.** All allocations of a small random instance are tried until one is EFX₀ by the definition. The instances have 4 or 5 agents and 8 or 9 goods, and every agent values exactly four goods. This tests the theorem and not the proof.
- **Random instances.** The proof is run from the start. After every round the new state, the commits and the increase of the key are checked from the definitions, and the final allocation must be EFX₀.
- **Planted and mutated states.** The same from states that are built to reach the rare cases. The script also requires that each of twelve rare cases occurs in at least one of these runs.
- **End to end.** Any instance with at most four valued goods per agent, with ties and zero goods. The final allocation is checked with the original values.
- **The referee's state for Lemma 6.4.** The state that showed that the lemma was false as first stated.
- **Broken controls.** One step of the proof is changed each time, and the run must report failures. If it does not, the script fails.

## What they do not show

- A test cannot show that the text argues correctly for a step that works.
- The program and the text have the same author. The referees' own programs are not included.
- Controls 5 and 6 are weak. Failures are rare and come in bursts, so many seeds show none in 20 seconds. The script starts these two with seeds that are known to show one, and tries others if they do not.
- Case 2 of Section 7 after the second try in case 6 never occurred.
