# Differences between the paper and the Lean files

The Lean files were written from `simple.tex`, the earlier text from which the paper in `../paper` was made. It is not in this repository. No step of it turned out to be wrong, and no lemma had to be changed in substance. This file lists the
small facts that were added and the places where a definition or a statement has another form in Lean. Where the paper has taken over the form of Lean (numbers 12, 14, 16 and 17), the number says so.

## Facts that were added

1. **Values.** The reduced instances in Lean have natural-number values. `Reduction/Values.lean` replaces real values, or values in an ordered cancellative
   commutative monoid, by natural numbers that keep all strict comparisons between bundles. The paper works with real values and needs no such step.
   In Lemma 2.1 the values are therefore multiplied by a large number before the small terms are added.
2. **No agents.** The reduction in Lean may end with an instance without agents and goods. The paper stops at one agent. The bound and the statements about
   states assume at least one agent.
3. **A run has a result** (`Run.exists`). The paper gives the new bases inside the definition of a run. In Lean the state after the run is a part of the data
   of `Run`, so its existence has to be shown.
4. **Walks** (`Loading/Defs.lean`). Reaching is transitive, a walk that stops does not visit an agent twice, two agents that reach each other are equal, and
   the walks stay as they are when one more agent is loaded (`WReach.mono`, `WStops.add`).
5. **`{b_w}` and `K_w` are not edges of a leader `w`** (`Leader.not_edge`). So an agent on a walk that gives `{b_w}` to `w` is released (`Load.gives_b`).

## Another form

6. **Three relevant goods.** An agent with three relevant goods has `d = c` in Lean, and the predicate `Rank3`. So `{b, c, d}` is `{b, c}` for it.
7. **The scale.** `φ` is the number of values below in the list of values of admissible bases, after the two exceptions, shifted for mild agents. This is the
   numbering of the paper, and it starts at 0 for the agents that are not mild.
8. **Regular states.** (V1), (V2) and (V3) are the fields `v1` with `v2`, `v3`, and `top`.
9. **Runs.** The agents are `y 0, …, y (r-1)`, and `H j` is the set that `y j` receives. "`x` itself gives at most one good of `B_x`" is written as "`x` keeps a
    good `k` of `B_x` that it does not give". For a base with two goods this is the same.
10. **Lemmas 4.1 and 4.4** have the same argument for (V1) to (V3) and for the sum. Lean does it once, for the structure `Exchange`.
11. **Commit systems** are maps `m ↦ (x, e)`. So different commits have different agents `m` by definition.
12. **Loadings** are split into `Load` (exits, edges, released agents, and (L2) to (L6) as far as they do not speak of held goods) and `Hold` (the held goods,
    with (L1) and the rest of (L2) to (L4)). Step 4 of Proposition 7.3 uses the lemmas on walks before it is fixed who holds what, and this makes it precise.
    The order of the loaded agents is given by numbers. "The cost is disjoint from the pile" is written as "every good of the cost is held by somebody".
    The paper in `../paper` now has the two parts of Lean: (L1) to (L6) of its Definition 6.2 for `Load`, and (H1) to (H3) for `Hold`. (H1) is (L1)
    of `simple.tex`, and (H2) and (H3) are taken from its (L2) to (L4).
13. **"No walk returns"** is written as "every walk stops". For finitely many agents this is the same.
14. **Lemma 6.5(a)**, second part. A difference from `simple.tex` only, which states it for `K_j ⊆ J`. Lean and the paper in `../paper` have `K_j ⊆ B_v ∪ J` with
    an agent `v` that is not loaded.
15. **Lemma 6.5(b), Lemma 7.1.** "No run contains the gift (all gifts along the walk)" is stated for the runs along walks of Lemma 6.4. `MLoad.soft_end` gives the
    end of the landings, which is not released, and `Load.land_run` the contradiction.
16. **Lemma 6.6.** A difference from `simple.tex` only. Lean and the paper in `../paper` exclude the returning walk of one more small agent by Lemma 6.5(b), and not
    by repeating the argument with the order.
17. **Proposition 7.3.** In Step 1 the set `Y` is a smallest subset of the pile with the property, and `g` is any good of it. This is a case of adding goods one after
    another. In Step 2, a difference from `simple.tex` only: for a leader `x` with `b_x` in the pile, Lean and the paper in `../paper` use only that `B_v` contains a
    good of `K_x`, and not `K_x = B_v`.
18. **The bound.** `EFX.target4_rounds` is Remark (1) (Theorem 7.5 of the paper in `../paper`) for every reduced instance with `n ≥ 1` agents, with the bound `(15n+1)(n+1)n` of the paper. It holds for all
    sequences of regular states with increasing keys, and not only for the exchanges of the proof.
