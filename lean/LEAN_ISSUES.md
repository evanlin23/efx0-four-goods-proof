# Issues found while formalizing `FULL_TARGET4.md` (a6920b9dd)

Severity: **gap** (the text is wrong or misses a case), **statement** (the Lean statement differs), **note** (harmless, or a simplification).

## Sections 1-4: fully proved. No gap was found.

1. *note, 4.7.* The hypotheses "o is free" and "x ≠ o" are not used. The Lean lemma is without x ≠ o.
2. *statement, 4.6.* The text lets the choice of the next agent on a chain vary with u and maximises over the choices. In Lean the choice is one fixed function of the set of
   possible next agents, and the maximum is over (P,C) only. This works for 7.8 (item 14) and for the path in `S8`.
3. *statement, 1.2.* No limit: one explicit perturbation inside ℕ (see README).
4. *note, 2.2.* An agent can be mild and locked at the same time (for example a, b, c, d = 10, 8, 6, 3). Then both exceptions in the definition of φ
   apply to the same agent. The text does not say so, but 2.3 is true for such agents as well.

## Sections 5-9: 5.1-5.7, 6.1-6.3, 7.4 (for whole states) and 7.8 are proved. No gap was found in them.

5.8, 5.9, 6.4, 6.5(a),(b) and 7.1 were proved too, but are not used any more and are no longer in the project (item 15). Of 5.10, 6.6, 7.2, 7.3, 7.5-7.7, 8 and 9 there is no
proof in this project.

5. *statement, 5.6.* Rule s (Section 3) is now a field `rs` of the structure `Exch`: if `z_t` changes its base and `low_t` is not empty, then a member of `low_t`
   gets the base {t}. The text says "all exchanges below follow Rule s", but the list of hypotheses of 5.6 does not repeat it. Without it the new state can be valid
   and still leave TT*, because 3.1 needs an agent with top t at {t}. Kinds (v) and (vi) contain Rule s already; the field is needed when `z_t` moves in
   another way. So whoever applies 5.6 has to check Rule s.
6. *statement, 5.6.* The exception (a claim with three goods that contains K_y strictly, y of kind (v)) is a hypothesis of `lemma5_6`. It is to be excluded at each use, as in the text.
7. *statement, 5.7 and 5.9.* They need that no live free agent has an empty base (`h0`): otherwise a frozen agent can hand its good to such an agent, on which
   `s` is not defined. The text assumes this for all later sections in the sentence after 4.9, but the list in 9.1 of what 5.7 needs in the state P^
   ("only the lemmas of the first item, and the map s") does not name it. It is harmless: P^ and P differ only in the base of p, which is K_p.
8. *simplification, 5.7.* The proof is split into reusable parts: `S5/Moves` (several moves at once give a state), `S5/Walk` (one step of `s`, the goods it uses,
   and that different agents use different goods). A walk of Section 8 can use the same parts.
9. *simplification, 6.4.* The proof can stop at the **first free agent** on the walk from x_j, whether or not S' = S and whatever that agent is (S, a node, or j itself).
   It gets a needed good, so it rises strictly; its base goes to J (to x_j if it is j). Nobody falls, so the state is an improvement by Sigma. The case "S' = S, follow s
   to a node" is not needed. The Lean lemma (`lemma6_4'`, no longer in the project) is also sharper: K_j only has to avoid the goods of commits (K_j inside G, not inside G_0).
10. *simplification, 6.1.* Lemma 6.3 is true for an agent v of S as well, with the same proof. Then 6.1 is a corollary (v = o_0, Y = G_0, N = the uncommitted soft agents),
   and the first half of its proof is not needed. The Lean lemma is `lemma6_3'`.
11. *note, 6.3.* The hypotheses "held goods are outside Y" and "held bundles are disjoint" are not used. In the case T = K_v with v soft, the text says that the first
   child on the path rises strictly. This is right, and Lean needed a separate lemma for it (`S6/SelfLand`): K_v meets the base of a proper descendant of v, so some child of v gets a new base.
12. *statement, 7.8.* The first Lean version of hypothesis (b) said only that every ancestor of a moved agent of Q0 moves. That is too weak: a locked first child c with
   E_c = B_o could get {t_c, k} and keep its phi, and then a member of Q0 has moved with Sigma unchanged. Fix D2 of the text excludes this ("the first agent that moves is of
   kind (i), or is not locked and of kind (ii)"). The Lean hypothesis `hp` now says exactly this. So D2 is really needed; the hand proof is right here.
13. *note, 7.8.* Only "Sigma is equal" is used, not "Phi is equal". The proof has two independent halves: counting (`L7_8`) and "moves of U and of agents z_t with U_t nonempty
   keep Q, H and the commits" (`S7/Stay`). 6.5(b) uses only the second half.
14. *note, issue 2.* The fixed choice of the next agent on a chain works for 7.8 and 6.5: the sets of candidates are the same in P and P', so the chains are the same.

15. *change of plan.* The path now follows `ALGO_TARGET4.md` (branch efx-k4-simplify2, f719af9cd), so items 9, 12 (in part) and 14 are about lemmas that are no longer in the project
   (5.8, 5.9, 6.4-6.6, 7.1, 7.3; the proofs are in the history, up to fe38e47af). **`IsCommit` has changed:** a commit belongs to a lazy agent, and its exit can be of any type.
   7.8 is still true for such commits, and proved. Reason: if the exit x falls, it gets b_x or c_x, d_x, but these goods lie in the base of e(u) or in the cost, which do not move.
16. *ALGO_TARGET4.* Two simplifications. (a) 7.2 needs no cases for the agent p at which the path closes: the cycle passes the last main v, and it contains an option in full, or
   else two lazy agents lead by landings to the same soft agent, against 5.2. Proved (`cycle_main`). (b) If one demands that the map on loaded agents has no cycle at all, then the
   inner-cycle case of 6.3 disappears. Proved (`alone_self`, `alone_node`).
17. *mistake in a Lean statement (not in the text).* The first version of `run_strict` did not say that the agent with an option in full is in S or U. For a frozen y with
   base {g} that passes g on, the arc ({g}, no cost) to its successor also satisfies `IsOption`. So the statement said that no exchange contains a frozen agent. The hypothesis has been
   added; every use has it. For the text: the definition of an arc must say that its owner is in S or U (Section 4 does).
18. *ALGO_TARGET4, 6.4.* False as stated if b_{z_t} lies in the cost of a committed agent (found by the referee, efx-k4-ref-simplify2 at 848b3d304, F1). The Lean statements
   `start_lazy` and `main_b` exclude this.
19. *mistake in a Lean statement (not in `ALGO_TARGET4.md`).* The first version of `main_leg` said that some loaded agent on the walk has the exit z_t. But z_t can
   also be entered from an agent of H, whose base is a hard edge of z_t. In ALGO this cannot happen, since exits are never pair holders there. There are states that are maximal for
   (Φ,Σ) with such a walk (found by two small programs that are not in this repository; not checked in Lean, and not known to satisfy all of `Ctx`). Repair: DEVIATIONS.md, no. 15.
