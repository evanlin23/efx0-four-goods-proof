# Items D3–D15 of the paper session, checked against ALGO_TARGET4.md @ 7b4637e6c

Source of the items: efx-k4-paper @ 7e4034c5, `paper4/notes/TRANSCRIPTION_ISSUES_S2.md`, parts D and E. Each item was re-derived by hand against the text at 7b4637e6c. One AI session; nothing was run.

**Result: no item is a gap. Every statement holds.** D14 is correct in substance but its sentence is imprecise and should be replaced. D6 needs a better reason. The rest are missing reasons or pointers. The verdict PASS for 7b4637e6c stands; I recommend the replacement sentences below for the paper.

## D14 (construction, line 186: "the path closes with this leg by remark (ii), and the leg is cheap")

**Correct, with a missing reason. Not a gap.**

Setting: the main m_i is loaded and the last giver ℓ of its leg is released.

1. *The path does close with this leg.* By (I) the end n_t of every leg with last giver ℓ is on the path. So the leg closes the path: at the first agent on the path on which it lands, or else at n_t (remark (i)).
2. *ℓ is in S.* Suppose ℓ is soft. By (I) it was landed on in a leg k of the path whose main v_k is not loaded. The leg of m_i reaches ℓ by a landing. By 5.2 the landing on ℓ is unique, so the agent before ℓ is the same on both legs, and so on backwards. The leg of m_i starts at the loaded agent m_i ≠ v_k, so m_i itself was landed on in leg k. Then m_i was on the path before, and it is not a new main. (This is the argument of 6.3, line 174.)
3. *If the leg closes at its end n_t,* the cycle contains the arc of ℓ, carried out cheaply. This is possible by (I) (b_{z_t} ∉ D_ℓ) and uses no good of D_ℓ. This is the case 7.2 describes.
4. *If the leg closes earlier, by landing on an agent p on the path,* the cycle contains only the part of the leg before p: the arcs of m_i and of the soft agents j_1, …, j_s on which it lands before p, the last of which gives K_p to p. The arc of ℓ is not on the cycle, so nothing is needed from ℓ: no good of zone(ℓ), no good of D_ℓ, and b_{z_t} is not used. Every agent on this part is loaded and not released: m_i is new on the path, the j's are not on the path (p is the first), and a released soft agent is on the path by (I). So their arcs are carried out in full with their own costs, which are not in Y. The goods of D_ℓ that are in Y again may be used by other arcs of the cycle without conflict. The increase comes from the leg of p, as 7.2 shows ("Suppose now that the closing leg lands on p"); that argument does not use the closing leg at all.

So "the leg is cheap" is right when the arc of ℓ is on the cycle, and empty otherwise. The words "by remark (ii)" point to the wrong place: the reason is (I) and remark (i).

On the test variant "closing leg full although its last giver is released": it is wrong only when a good of D_ℓ, back in the pile, was taken as the cost of an arc on the cycle (or b_{z_t} ∈ D_ℓ fails to matter because the leg is full). Otherwise the full leg is also a valid exchange. So a test can miss it. The text's rule (cheap) is the safe one in all cases.

**Replacement** for "In that case the path closes with this leg by remark (ii), and the leg is cheap, as in 7.2":

> In that case the end of this leg is on the path by (I), so the path closes with this leg (remark (i)): at the first agent on the path on which the leg lands, or else at its end. In the first case only the arcs before that agent are carried out, in full, and the last giver is not used. The agents of these arcs are not on the path before this leg, so none of them is released. In the second case the leg is cheap, as in 7.2.

And in 7.2, line 208, after "The closing leg is cheap if its last giver is released, and otherwise full": "This concerns only a closing leg that is carried out to its end."

## D3–D13, D15

| item | verdict | replacement or added sentence |
|---|---|---|
| D3 (Chains, "u_0 ∉ Q") | Holds; reason missing. | "…but u_0 ∈ U is not in Q: the base of a soft agent has one good, and the base {c,d} of a mild agent is worth less than a, so it is the base of 2.2(c) and not one of 2.2(d). (All sets E_q have two goods, so the bases B_{u_i} are not empty.)" |
| D4 (4.1(c), "one of the two forms there") | Holds; pointer ambiguous. Only the forms of a path arc are meant. | "(c) *All this holds in the same way if x = m*, that is, if there is a g-path as in the definition and T = B_{q_k} or T = {h,g} with h ∈ B_{q_k} is an edge of m itself. Then m gets T. The proof is the one for path arcs, word for word." |
| D5 (4.2, "impossible only if K_j = B_e") | Holds; reason missing. | "If K_j lies strictly inside the bundle of e and K_j ≠ B_e, then K_j has a good of Y, since \|B_e\| ≤ 2, and j takes it. If K_j = B_e, the procedure stops here with outcome (b):" |
| D6 (6.3 (E4), "since regions are disjoint") | Statement holds; the reason does not cover h ∈ Y. Regions stay disjoint as sets also after a release (line 168), so the first faller is covered. For h ∈ Y, or h in the zone of an agent that is not loaded, one needs D_i ∩ Y = ∅ for the agents i whose T_i is handed out. The head is no problem because its bases have at most two goods. | Replace "None of these goods lies in a set T_i that is handed out, since regions are disjoint, …" by: "None of these goods lies in a set T_i that is handed out. Such a T_i belongs to a loaded agent i on the leg that is not released. So T_i ⊆ region(i), the cost D_i does not meet Y, and region(i) is disjoint from region(ℓ′), from region(ℓ) and from the zones of all other agents. T_{ℓ′} is not handed out if ℓ′ is released, and T_ℓ is handed out only in the cycle, where the head is not used. The bases of the head have at most two goods, so they do not strictly contain K_f, also when K_u or β lies in D_{ℓ′}, which is in Y again." And in (E3): "The assumption on e(i) in 3.1 is Lemma 3.2." |
| D7 (6.2(b) inside a cycle) | Holds, and it needs less than Modes. x is not a z_t with U_t ≠ ∅, so it is never a faller, on any leg; receivers are nodes, in U, and x ∉ U. s(x) needs b_x, so it is not in U and is no z. Modes is needed only for "each agent gets one base". | Add to 6.2(b): "This also holds when the leg is part of a cycle of several legs: fallers are agents z_t with U_t ≠ ∅ and receivers are in U, and x and s(x) are neither." |
| D8 (6.4, "as above") | Holds; (E1) not said. | "(E1): the new bases {β} and {t} have one good, and J′ gains only K_u, from the base of the free agent u. (E2), (E4), (E5) are as in the head of 6.3 (h2)." |
| D9 (5.2, "used at once by 6.3") | Holds; pointer incomplete. | "It is used at once: in Step 2 by 6.3 (h1), and in Section 7 by case 1, which is 6.3 (h1) again. 6.3 uses 5.2 only for arcs chosen before this one." |
| D10 (holders, Step 2 (a) and Section 7 (a)) | Holds. In Step 2 the goods go to v, to Q in zone(v) and to soft agents that are not loaded; in Section 7 to e(v) and to Q in zone(v). Holders are loaded agents of S and soft agents (their bases are outside zone(v)), agents e(u) with u ∈ C, released agents (in S or loaded soft), and the holders of a good g₁ in the zone of an earlier main. | Add in both places: "As in Step 1, the agents that get goods of Y are not holders: v is not loaded and was not a main before, and zone(v) is disjoint from the zones of all loaded agents and of all earlier mains." |
| D11, first part (7.1, "only as a main") | Holds; one case not named. | "A committed agent u can get a new base only as a main, with its whole leg: in 6.4 the receiver is not loaded, and in 7.3 every receiver is on the path and is a main (a lazy agent is not landed on), or is v, which is not loaded." |
| D11, second part ("as shown in 6.3 and 7.2") | Holds; the pointer is right in substance (7.3 reuses the (E4) part of 7.2) but should say so. | "…as shown in the proof of 6.3 for the head of 6.4, and in the (E4) part of the proof of 7.2 for the cheap legs of 7.3." |
| D12 (7.3, "would rise by 4.1"; (E2) for f) | Holds. | "If the chain of v had a second agent, the agents of the chain other than v would get complete edges and rise by (P1). They are neither fallers nor receivers, so Σ would rise." And: "(E2): f is a faller that goes to K_f, and its receiver p is in low_t." |
| D13 (case 6, case (a) for g₁) | Holds. | "In case (a) the path goes on with the first arc A and its cost D = {g₁,g₂}. The good g₁ is held in the zone of v as in 4.2, and g₂ is the remaining good, which ℓ holds if it is released below." |
| D15a (3.1 Regular, "by (E2)") | Holds. | "So low_t ≠ ∅ in P: in the first case the agent itself is in low_t, and in the second this is part of the definition of a faller in (E2)." |
| D15b (3.3, use of "x ∉ U") | Holds; it is used for the rise. | "So a free x is not soft, and the exception of (P1) can occur only for a frozen x, as treated below." |
| D15c (2.3 (P2)) | Holds. | Insert "(note π(B′) ≤ v(B′))" after "If π(B′) ≥ π(B), then π(B) < v(B)". |
| D15d (whose edge a commit is) | Holds. | In Section 2 after "As \|B_e\| = 2, T_u has three goods": "It is an edge of an agent x ≠ e with base {a_x}, by 2.2." |
| D15e (for o ∈ S, no q has E_q = B_o) | Already answered by [W7H-3] in 4.2 at 7b4637e6c ("or m ∈ S and \|B_e\| = 1"). | none |
| D15f (Section 8, Φ ≤ n) | Holds. | "…because Φ ≤ n, every φ_i has finitely many values, and \|C\| and Λ are at most n". |

None of these changes a step, a case or a hypothesis that another lemma uses.
