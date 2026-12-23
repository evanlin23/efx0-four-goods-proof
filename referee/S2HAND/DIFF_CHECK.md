# Diff check: 94cadc18 → 7b4637e6c909d8b2ebe5a4112975c9fb567375b4 (combine/simplify2/)

**Verdict for 7b4637e6c: PASS.** I read `git diff 94cadc18 7b4637e6c -- combine/simplify2/` by hand (three files: `ALGO_TARGET4.md` 13 changed lines, `CHANGES.md`, `STATUS.md`; nothing under `code/`). Every change in the proof text adds a reason or rewords a sentence. No definition, hypothesis of a lemma used elsewhere, step or case changes. My three required fixes are resolved, and with them I have no required fix left. One AI session did this check, by hand; nothing was run.

| tag | line | what changed | my check |
|---|---|---|---|
| W7H-1 | 205 (7.1) | "Y" → "a pile of this round after Step 0, in the present one or in an earlier one"; reason added that no such pile holds a cost of C; same in the sentences on x and on fallers | **Resolved, and the author's refinement is right and needed.** The first pile is all of J and does contain the costs of C; Step 0 removes them, and they never return because only agents of S and soft agents are released. Every good of J used in an exchange of 6.4 or 7.3 was in a pile after Step 0: β ∈ Y; β ∈ D_ℓ with ℓ ∉ C (D_ℓ was in the pile until ℓ was loaded in Step 1 or 2); costs of loaded agents of S and of soft agents on the legs (same); costs of case-6 arcs (taken from the pile of that step); K_f ∩ Y. Committed agents do not move, so their costs are not used. Hence D_u ⊆ J′. The sentence on what a faller gets (a pile good, or a good in the zone of an agent of S ∪ U outside C) covers b from zone(ℓ) or zone(v_k), β, and K_f ⊆ B_v ∪ Y; none is in region(u) = zone(u) ∪ D_u. The sentence on K_y of a faller is right in the same way. It is enough. |
| W7H-2 | 76 (3.1) | "The new base of a mover is different from its old base" | Resolved. True in every use (I checked this in the first reading). |
| W7H-3 | 131 (4.2) | reason for E_x ≠ B_e | Resolved; the reason is the one I asked for. |
| W7-a | 146, 170, 174 | "loaded" is asked of the agents of S ∪ U whose arcs belong to the leg; nothing about the end; frozen agents are never loaded | Correct, and it is how I had read it: the end n′ may be a lazy agent that is not loaded, and its base then goes to J. The proof of "ℓ′ released ⇒ ℓ′ ∈ S" only walks back over agents whose arcs are on the leg, so it still works. No hypothesis got weaker in a way a use depends on. |
| W7-b | 201 (Modes) | last giver of a direct leg is its main, not loaded, never released | Correct; a clarification. |
| W7-c | 3, 235 | status sentence, word count | Not part of the proof. The description of my verdict ("pass with fixes, wording only") is accurate. |
| P-D2 | 66 (Chains) | the order of agents is fixed once for the instance | Harmless and useful: Step 2 and 7.1 compare chains in P and P′. |
| B6 | 52 (scale) | why φ exists | Correct. With distinct subset sums the only tie in π is {a,d} with {b,d} for a locked agent; for a mild agent {b}, {c,d}, {a} are consecutive in π among admissible bases (my script checked this with π, not v), so numbering in order with 0, 0, 1 there gives φ. |
| B23 | 119 (4.1) | chain and path agents meet (E1), (E2); (E3)–(E5) do not concern them | Correct: goods from the zone and D; φ not smaller and new bases are pairs, so no move {c,d} → {b}; they are free, so none is a z_t with low_t ≠ ∅ and none is a faller; a pair cannot strictly contain K_f. Cosmetic: "agents of the chain" here means the chain without m, as in (a). |
| B40 | 177 (6.3) | (E5) spelled out for z_{t″} with U_{t″} = ∅ | Correct; it is what the old "goes to its node" meant, said exactly. |
| B49 | 205 (7.1) | "an agent that does not move keeps its edges" | Correct; edges depend only on the own base. |

`CHANGES.md` and `STATUS.md` describe these changes and the three referee verdicts accurately. Their claim that no line of the program changed agrees with the diff (no file under `code/` is in it).

Remaining remark, not required: in line 119 write "the agents of the chain (without m) and of the path".
