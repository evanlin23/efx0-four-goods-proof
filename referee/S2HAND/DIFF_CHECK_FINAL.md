# Final diff check: 7b4637e6c → 93542a6072de0399187f8a39c25db72751ba99c5, combine/simplify2/ALGO_TARGET4.md

**Verdict for 93542a607: PASS.** I read `git diff 7b4637e6c 93542a607 -- combine/simplify2/ALGO_TARGET4.md` line by line (27 changed lines, one commit). Every change is wording or an added reason, every added reason is correct, and no step, case or definition changed. One hypothesis changed in wording, (E4) of Lemma 3.1 [P-7]; it is treated first. One AI session, by hand; nothing was run. I did not check `CHANGES.md` or the tests at 68c38bc6c.

## [P-7] (E4): "nor inside" → "nor strictly inside a base that stays the same" (line 80)

Both claims of the author are **confirmed**.

*Claim 1: the proof of 3.1 needs only the strict form.* (E4) is used once in the proof, in (V3), line 86: an edge T′ of y lies **strictly** inside a base Y of another agent; if y is a faller, then T′ = K_y with y at {b_y}, "against (E4)". Y is a new base or a base that stays the same, and the containment is strict in both cases. The parts (V1), (V2), *Regular* and *Key* do not use (E4).

*Does K_f equal to a base B_w that stays the same break anything?* No.
* (V3) speaks only of edges strictly inside a base. An edge equal to a base is allowed in a valid state, and Lemma 2.1 also needs only strict containment.
* (V1), (V2): a faller at {b_f} needs only t. The goods of K_f are not needed by f, and K_f is an edge of two goods, not a need. Whether a good of B_w is needed by another agent does not depend on f.
* Regularity and the key do not depend on where K_f lies.
* Nothing later uses "K_f is not a base". After a fall f is soft or a frozen mild agent at {b_f}, and K_f = B_w is then an ordinary soft edge that equals a base; the next round treats it by 4.2 (the exception T = B_e, D = ∅) like any other.

*Claim 2: the uses prove only the strict form.* Confirmed. 6.3 (line 177): "h is in J or in a base with at most two goods. So K_f is not strictly inside an old base". 6.4 refers to this. 7.2 (line 211): "So K_f is not strictly inside an old base". 7.3 (line 218): "A good of K_{f′} is in J or in a base with at most two goods, so no old base matters". Each shows that K_f is not inside a base of three or more goods, which is the strict form. None shows that K_f differs from a base of two goods, and none needs to.

So the old wording could be read as asking more than the uses proved, and the new wording states what the proof of 3.1 uses and what the uses prove. This makes the text consistent. It is not a change of the argument.

## D14 [P-1] (lines 186, 208)

The text matches `D14_RECONCILE.md` word for word in substance, including the optional clause "(it is soft, so it is loaded)", and the added sentence in 7.2. Correct.

## All other changes

| tag | line | kind | check |
|---|---|---|---|
| status | 3, 235 | status text, word count | Not part of the proof. I cannot check the sentence on the Lean proof and did not try. |
| H-D15c | 58 | added reason | π(B′) ≤ v(B′): correct. |
| H-D3 | 66 | added reason | Correct: soft base has one good; mild {c,d} is 2.2(c), not (d); E_q has two goods. |
| H-D15d | 68 | added reason | Correct: a 3-good edge has its owner at {a_x}; x ≠ e by the definition of a claim. |
| H-D15a | 87 | reworded reason | Correct. |
| S2HAND-opt | 96 | wording | Correct: minimal among the edges of all agents that lie in T. |
| H-D15b | 96 | added reason | Correct: a free mild agent at {b} is soft, and x ∉ U. |
| H-D4, P-11 | 123–124 | pointer made exact; "D = {g}" | Correct; D = {g} is the cost of a path arc, as in the definition. |
| H-D5 | 129 | added reason | Correct: a pair inside B_e ∪ Y that is not B_e has a good of Y, since \|B_e\| ≤ 2. |
| H-D10 | 145, 186 | added reason | Correct in both places. |
| H-D9, P-10 | 152 | pointer made exact | Correct. |
| S2HAND-opt | 164 | wording | Correct. |
| H-D7 | 164 | added reason | Correct. In the branch concerned x is a frozen mild agent at {b_x}, so it holds no top; s(x) has a need, so it is no z_t; an agent of U needs only its top. |
| H-D6, P-8 | 177 | reason replaced by a complete one | Correct; it is the sentence of `D_ITEMS.md`. |
| H-D8 | 181 | added reason | Correct. |
| P-6 | 182 | the state written out | Correct. I recomputed it: agents 0, 1, 2, 3 are mild; agent 0 is z_0, agent 1 is lazy with top 0, agent 3 is lazy with top 3; {4,5,6} is worth 15 > 13 for agent 0 and no pair in it is worth more than 13; b of agent 0 is good 4. |
| H-D13 | 195 | added sentence | Correct. |
| H-D11, P-9 | 204–205 | added reason, pointer | Correct. |
| S2HAND-opt | 209 | pointer to *Modes* | Correct. |
| S2HAND-opt | 213 | added reason for k ≥ i | Correct. |
| H-D12 | 218, 220 | added reason | Correct. |
| H-D15f | 225 | added reason | Correct. |

No change touches the order of the cases, a definition, the statement of a lemma other than the wording of (E4), or the key.

My earlier verdicts stand: PASS WITH FIXES for 94cadc18, PASS for 7b4637e6c, and now PASS for 93542a607, with no required fix open.
