# Pre-open verdict: combine/simplify2/ALGO_TARGET4.md @ 94cadc18

Referee: outside reader, by hand. Written **before** opening any program, test file, `CHANGES.md`, `STATUS.md`, `TESTS.md` or earlier referee report. Only `ALGO_TARGET4.md` (Sections 1–8) was read. Line numbers are those of the file at this commit.

## Verdict

**PASS WITH FIXES.** I found no mathematical gap in Sections 1–8. Every lemma, step and case was re-derived by hand. The fixes below are corrections of wording (one sentence of 7.1 is false as written, though what the proof needs from it is true) and requests to say explicitly things the proof uses silently. None changes the argument.

What I did beyond reading:
* Re-derived each exchange against (E1)–(E5) of Lemma 3.1, including "every agent gets one base" and "every good is used once".
* Tried to build bad states for the places named in the task (chains, Step 2 old commits, the cycle of 6.3, the restriction of 6.4, 7.1, 7.2 (E3)/(E4), 7.3, case 6 with two cost goods). Each attempt ran into a hypothesis that the text really has (case 3 before cases 4–6; (I); 5.2; "ℓ ∉ C"). I did not find a state that breaks a step.
* Own script `check_single_agent.py` (in this directory; mine, not the author's): for all 4-good value vectors from {1..21} and 200,000 random 3- and 4-good vectors (134,621 critical ones with distinct subset sums) it checks the table of 2.2, that all edges are admissible, the remark on three-good edges, the scale, (P1), (P2), and 3.4(a),(b). No failure. This covers only single-agent facts. The multi-agent lemmas (3.1 onward) are checked by hand only.

## Table

| item | lines | status | reason |
|---|---|---|---|
| Lemma 1.1 (reduction, perturbation) | 13–15 | correct | Deleted agents value all later goods ≤ own bundle; bundles of ≤ 1 good are never objected to; ε·2^r separates equal sums and keeps strict ones. |
| §1 mild / locked | 17–19 | correct | Critical ⇒ 3 or 4 goods; definitions consistent. |
| States, (V1)–(V3), Lemma 2.1 | 23–31 | correct | A violated EFX₀ inequality gives an edge of i inside X_j∖h, disjoint from B_i. |
| Lemma 2.2 and table | 33–50 | correct | Re-derived; also by script. |
| Scale, Lemma 2.3 (P1),(P2) | 52–58 | correct | Only two pairs (B,B′) have φ(B′) ≥ φ(B) with v(B′) < v(B); both treated. Script agrees. |
| Kinds, S, Q, U, hard/soft | 60–62 | correct | Case list of live agents is complete. |
| Regular states exist | 64 | correct | |
| Chains end | 66 | correct | u_i ↦ u_{i+1} is injective (E_q = B_{u_i}, bases disjoint and nonempty), u_0 ∉ Q. Uses nothing but the definition, so it holds in every regular state. |
| Claims, commits, key | 68–72 | correct | A 3-good edge has owner at {a_x}; so x ≠ u, x ∉ Q. |
| Lemma 3.1 | 76–88 | correct, wording | (V3) proof ends with "As o moved, B_o = K_o": needs that a mover really changes its base. True in all uses; say it in the definition of *mover*. |
| Lemma 3.2 | 90–91 | correct | Uses 3.1 without claims; x free is not a z_t with low_t ≠ ∅. |
| Successor, no repeat | 93 | correct | |
| Lemma 3.3 | 95–96 | correct | "minimal among all edges inside J" must mean: among edges of all agents that lie in T. |
| 3.4 (a),(b),(c), zones | 98–105 | correct | (a),(b) also by script. |
| 3.5 easy cases | 107 | correct | |
| Arcs | 113–117 | correct | |
| Lemma 4.1 | 119–124 | correct | Cascade checked for both forms of T; g is used at most once; e gives exactly t_{q_1}. |
| Lemma 4.2 | 126–131 | correct | E_x ≠ B_e uses that e is the end of the chain (m ∈ U) or \|B_e\| = 1 (m ∈ S); worth one clause. |
| Loading, holders | 135 | correct | |
| Step 0 | 137 | correct | |
| Step 1 | 139–141 | correct | |
| Lemma 5.1 | 142–143 | correct | |
| Step 2, three bullets | 145–150 | correct | Old commits stay: chain unchanged (Q and bases of Q unchanged), D_u ⊆ J′, owner of T_u is at {a}, so it is not v; v has only the need a_v afterwards. |
| 5.2 | 152 | correct | |
| 6.1 legs | 158–161 | correct | |
| 6.2 | 163–164 | correct | In (b) "the end z_t of the leg" – the end was defined as n_t; cosmetic. |
| Invariant (I) | 166–168, 199(ii) | correct | |
| Lemma 6.3 | 170–178 | correct | Cycle alone: it is the whole leg of n′, a loaded agent, and returns to n′; agents before n′ and the head do not move. Released soft last giver excluded through 5.2 – argument is right. |
| Lemma 6.4 | 180–182 | correct | "ℓ ∉ C" is needed twice in 7.1 (D_u ⊆ J′; and h ∈ region(ℓ) outside region(u)). Both uses of 6.4 satisfy it: case 5 has β ∈ Y, case 6 proves ℓ ∈ S or soft. |
| §7 construction, cases 1–6 | 186–197 | correct | Cases complete: a landing is case 1 or 6; a hard arc has exit frozen or in S; exit z_t with U_t ≠ ∅ is case 4/5 unless 2/3 came first; all else case 6. In case 6, \|D\| ≤ 2 holds. |
| Remarks (i)–(v), Modes | 199–201 | correct | |
| Lemma 7.1 | 203–205 | correct, **one sentence false as written** | "Goods that leave J come from Y, or from costs of loaded agents that are not in C": in 7.3 the cycle may also use costs D_k of earlier case-6 arcs of unloaded mains (e.g. a landing with one cost good), which are in an *earlier* pile, not in Y. The same in the next sentence ("all goods that move come from …"). True statement: they come from a pile of this round (present or earlier), and no pile ever contains a cost of C, because agents of C are never released. |
| Lemma 7.2 | 207–214 | correct | (E4) second bullet re-derived for all orders of i (step where T was chosen) and k (leg where f falls), including k = i on a closing leg whose last giver was released earlier (then the node was on the path and case 3 would have applied). |
| Lemma 7.3 | 216–221 | correct | |
| §8 | 225 | correct | Key strictly rises in every improvement: (S1)/(S2) raise (Φ,Σ); Step 2 bullet 2, case 2 and 7.3-plateau raise \|C\| with (Φ,Σ) fixed; 6.4 lowers Λ with (Φ,Σ,\|C\|) fixed. |

## Required fixes

1. **7.1, lines 205.** Replace "come from Y" / "from Y" (three places in the proof) by "from a pile of this round, present or earlier", and add: "no pile contains a cost of C, since agents of C are never released". As written the first sentence is not true for costs of earlier case-6 arcs.
2. **3.1, line 76.** Say that a mover gets a base different from its old one (used at the end of the (V3) proof).
3. **4.2, line 131.** After "E_x ≠ B_e" add the reason (e is the end of the chain; for m ∈ S, |B_e| = 1).

## Recommended (not required)

* 3.3: say "minimal among the edges of all agents that lie in T".
* 6.2(b): "the end z_t" → "the exit z_t before the end".
* 7.2 "Goods are used once": refer to *Modes* for agents of U shared with the closing leg (the closing leg is cut at the first agent on the path).
* 7.2 (E4), second bullet: add the sentence "if f falls on a leg k < i that did not close the path, its node is the next main and so was on the path when T was chosen" – this is the step the reader must supply for "k ≥ i".

## Places I am least sure of

1. **7.2 (E4), second bullet** (line 213): the timing argument (node on the path before/after T was chosen; ℓ released before/after). I went through all orders and found it right, but it is the densest step.
2. **7.1 for the exchange of 7.3** (line 204): that in a plateau the only movers are receivers, fallers and landed soft agents. It rests on 4.1 (any chain or path agent rises) and 6.2 (any agent of S or frozen non-faller on a leg gives a strict event).
3. **Goods used once after a release** (lines 197, 209): D_ℓ returns to the pile and may be the cost of a later arc; this is safe only because every later leg through ℓ ends at the same node and closes the path cheaply.
4. **6.3, "ℓ′ released ⇒ ℓ′ ∈ S"** (line 174): walks back along landings with 5.2.
5. **3.1 (V3)** with a claim on a mover (line 86).
6. **4.1 cascade** (line 124) when the whole base of q_k is taken.

I checked these by hand only. No multi-agent step was machine-checked by me.
