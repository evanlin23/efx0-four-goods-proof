# D14: reconciliation with the paper referee (efx-k4-ref-paper @ 76efc31b0, REFEREE_PAPER.md lines 37–60)

Checked by hand against ALGO_TARGET4.md @ 7b4637e6c. One AI session; nothing was run.

**The paper referee is right, and step (4) of my `D_ITEMS.md` (D14) is wrong. I withdraw my replacement sentence for line 186 and my added sentence for line 208. Use the paper referee's text.** The verdict does not change: no gap, PASS for 7b4637e6c.

## What was wrong in my step (4)

I treated "the leg of a loaded main with a released last giver ℓ closes earlier by landing on p" as a case that can occur, and said that then the arc of ℓ is not on the cycle and nothing is needed from ℓ. Both parts are wrong.

* The case cannot occur (below).
* Even as a description of a closing by landing it is inaccurate: the cycle starts with the whole leg of p, and what follows p on the closing leg *is* the leg of p. So the arc of ℓ is on the cycle, as the last arc of the leg of p. I looked only at the part of the closing leg before p and overlooked that the leg of p is in the cycle. If ℓ were released, the mode of the leg of p would matter; what saves the argument is that ℓ is not released. 7.2 "Increase" (line 214) proves exactly this, and I had read and accepted that passage, but did not connect it to D14.

My steps (1) to (3) stand: the leg closes by (I); ℓ ∈ S; closing at the end with ℓ cheap is fine.

## Check of the paper referee's argument, step by step (S2 numbering: D.6 = 5.2, F.2 (ii) = remark (ii), F.5 = 7.2)

1. *"The arc that lands on p belongs to the new main or to an agent that is not on the path, so it is on no earlier leg."* Correct. A landing arc belongs to an agent of U. An agent of U whose arc is on an earlier leg is a main or was landed on, so it is on the path. The agents of the closing leg before p are the new main and agents not on the path, since p is the first.
2. *"By 5.2 no earlier leg lands on p. So p is an earlier main, soft and loaded."* Correct. 5.2 allows one landing arc on p, and it is the one of step 1. An agent on the path is a main or was landed on by a leg of the path. A landed agent is soft, and all soft agents are loaded.
3. *"The rest of the closing leg after p is exactly the leg of p."* Correct; see (a) below.
4. *"That leg did not close the path, so ℓ was not released when it was taken, and by remark (ii) not later."* Correct. If ℓ had been released before the leg of p was taken, then by (I) the end of that leg was on the path and the leg would have closed it. A release happens only in case 6 on a leg that does not close the path; a later leg with last giver ℓ has the same end, which is on the path as the main after p, so it closes. The leg of p itself releases nobody, because p is loaded and releases happen only for a main that is not loaded.

So a leg whose last giver is released lands on no agent on the path. This also excludes that it lands on its own end, since that end is on the path by (I). I find no wrong step.

## (a) Is "the rest of the leg after p is exactly the leg of p" true, although the pile changes in between?

Yes. The leg after p is determined by data that are fixed for the whole round and do not depend on the pile at the time the leg is followed:

* the arcs A_j of loaded agents, fixed when they are loaded in Steps 0 to 2 (line 135). A release does not change the arc A_ℓ, its edge T_ℓ or its exit. It changes only what ℓ holds and whether the arc may be carried out in full or cheaply (lines 166–168).
* the map s on frozen agents and on S (lines 93, 141), fixed after Step 1;
* the nodes n_t, fixed with the state (line 64).

The only arcs that are chosen or replaced during Section 7 are arcs of mains that are not loaded (4.2 in the construction, the second try in case 6). The agent p is loaded, and so is every agent of U after it on the leg (landings of loaded agents go to loaded agents). There is no other cost choice and no guard in the definition of a leg (6.1). So the sequence of arcs and agents after p is the same now as when the leg of p was taken. Only the mode (full or cheap) could differ, and step 4 shows that it does not.

## (b) The sentence for line 186

The paper referee's text is right. In S2's numbering:

> In that case the end of this leg is on the path by (I), so the path closes with this leg. It closes at its end and not by a landing. Indeed, let p be the first agent on the path on which the leg lands. The arc that lands on p is on no earlier leg, so by 5.2 no earlier leg lands on p, and p is an earlier main. The rest of the leg after p is the leg of p. Its last giver was not released when the leg of p was taken, since that leg did not close the path, and not later, by remark (ii). So a leg whose last giver is released lands on no agent on the path. Its last giver is on the cycle, and the leg is cheap, as in 7.2.

And in 7.2, line 208, after "The closing leg is cheap if its last giver is released, and otherwise full.":

> If the closing leg lands on p, only its part before p is carried out. What follows p is the leg of the main p, which is in the cycle. Its last giver is not released, as shown under "Increase" below, so it is full.

One optional clause for the first text, after "p is an earlier main": "(it is soft, so it is loaded)". The argument needs it for "the rest of the leg after p is the leg of p".

The original sentence at 7b4637e6c ("the path closes with this leg by remark (ii), and the leg is cheap, as in 7.2") is therefore true as written; only its reason was incomplete.

## Effect on my other reports

* `D_ITEMS.md`, D14: steps (1)–(3) and the remark on the test variant stand; step (4) and both replacement sentences are withdrawn. I leave that file as pushed and record the correction here.
* `PRE_OPEN_VERDICT.md`, `REFEREE_S2HAND.md`, `DIFF_CHECK.md`: not affected. There I checked 7.2 as written, including the "Increase" part, and that reading was right.
* D3–D13, D15 in `D_ITEMS.md`: not affected.
