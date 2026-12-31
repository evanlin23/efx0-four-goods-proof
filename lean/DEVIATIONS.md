# Differences between the paper and the Lean files

Theorem 8.1 is proved in the paper only. Every other definition and statement of the paper has a version in Lean. None of these was found to be false, and none was
weakened. The points below are differences in form.

## The instance and the state

1. **Values.** The reduced instances in Lean have natural-number values. `Reduction/Values.lean` replaces real values, or values in an ordered
   cancellative commutative monoid, by natural numbers that keep all comparisons between sums of values. So in Lemma 3.1 the values are multiplied by a
   large power of 2 before the small terms `2 ^ r` are added, instead of adding `ε 2 ^ r`.
2. **Lemma 3.1.** Lean always adds four goods that are worth nothing, and not only as many as are needed. If one agent is left, it takes
   everything, and the reduced instance in Lean then has no agents and no goods. The paper assumes `n ≥ 2` after the reduction. The results on reduced
   instances in Lean hold for one agent as well.
3. **The start state** (Section 2.3) is a relation `Start` between a state, the set of the agents that take their tops, and the order in which the others
   choose. `start_exists` shows that there is one, and `start_valid` is Lemma 4.1(a) for each of them.
4. **No change of Table 1 instead of the best state.** The paper takes a valid state with the largest measure, and Section 8 explains that the proof needs only
   that no change of Table 1 is an improvement. Lean proves Sections 5 to 7 in this form: `NoGain` (Section 5) and `Final` (Sections 6 and 7).
   `noGain_of_max` and `final_exists` show that the paper's choice has these properties, and `theorem1` is the proof of Theorem 1.1 from it. The lemmas of
   Sections 6 and 7 need less: Row 1 of Table 1 is not possible (`Calm`), and no ring of the loadings that occur is an improvement (`Tried`). A program can
   test this, so the same lemmas prove `theorem1` and the correctness of the algorithm (point 16). `EFX.target4` follows from the algorithm.

## Trades and Table 1

5. **Trades.** The ring of a trade is a cyclic permutation `σ` of the agents, and `y` gives to `σ y`. The agents of the trade are those with `σ y ≠ y`.
   In (T2) "`x` gives at most one good of `Y_x`" follows from the good `p ∈ Y_x` that `x` does not give, so it is not said separately.
6. **The new state of a trade** is a part of the data of `Trade`, so its existence has to be shown (`trade_exists`).
7. **Full systems** are maps `m ↦ (x_m, T_m)`. That the goods `e_m` are different is written as "the sets `T_m` are disjoint".
8. **Table 1.** `Change` has the changes that Table 1 makes: one agent alone (Row 1), a trade (Rows 2 to 7) with what happens to the full agents, and one more
   full agent (Row 8). It does not say by which search the algorithm finds the ring, and it allows a change that the algorithm would not choose. A trade that is changed such
   that agents receive whole claims instead of halves is again a trade. `EFX.target4_rounds` says that one of these changes is an improvement whenever
   the state cannot finish, and it bounds the number of improvements however they are chosen. The program is the subject of points 16 to 20.

## Loadings and walks

9. **(L3)** The order in which the small agents are loaded is given by numbers.
10. **(L5)** The agents of the walk are `f^[i] v₁` for the map `f` of the pointers. The condition is written with the numbers `i`.
11. **"No walk returns to an agent"** is written as "every walk stops" (`Acyc`). For finitely many agents this is the same.
12. **Lemma 6.3.** `Load.walk_trade` is for the agents `f^[0] y, …, f^[n] y` of a walk. That they are different is an assumption, and it follows
    from `WStops.inj` where the lemma is used.
13. **Lemma 6.6.** The soft agents `j` take their goods of `K_j ∩ J` from the bundle of `m` at the same time and not one after another, and two of them can choose
    the same good. Then only one of them gets it.
14. **Lemma 7.2.** The last leader `f` on the walk is taken as the one from which the pointers reach `v` in the fewest steps, as in Algorithm 1.
15. **Proposition 7.4, Step 1.** Lean does not add the goods of the pile one after another. It takes a smallest set `A` of goods of the pile such that `Y_v ∪ A` is not clean for
    `v`, and any good `g` of it.

## The running time

16. **The program.** `solve` (`Run/Solve.lean`) is the procedure of Corollary 8.2 as a function that can be run: the reduction, the start state, at
    most `(6n+1)(n+1)n` rounds, and the handing out of the leftover goods. It goes through the phases of Algorithm 1 and does not choose a change by
    the rows of Table 1. First it tries all 16 sets of relevant goods for each agent (Row 1). Then, whenever an agent was loaded, it tries every ring
    formed by the first agents of a walk when the last one gives the first one any of its 16 sets of relevant goods, with holdings from Section 5 or
    with whole complements for the middle agents. For each candidate it tests from the definitions that the state is valid, that the full agents are a
    full system, and that the measure is larger.
17. **Corollary 8.2 and Theorem 8.1.** `EFX.target4_runtime` is Corollary 8.2: `solve` gives an EFX₀ allocation of all goods in at most
    `10300000 ((n+1)⁸ + (n+1)⁵ (m+1))` steps. Theorem 8.1 is about Algorithm 1, whose procedures find the improvement by Table 1 and keep lists of
    claims. Its bound `O(n⁵ + n³ m)`, and the bound `O(n⁵ + n m)` for the version in which worthless goods are merged, are not formalized.
18. **The cost model** (`Run/Timed.lean`). A program gives a value and a number of steps, and the text of the program says how many elementary
    operations each line has. This number is a part of the definition of the program, so whether it is right has to be read; the file says what is
    counted. As in the paper, one step is an operation on two values, on goods, agents or counters, or on sets of at most four goods. Larger bundles
    are tables. To read a value of the instance is one step.
19. **The reduction of the program.** An agent for which some good is worth at least all other goods together takes this one good and leaves, as in
    the procedure of Corollary 8.2; Lemma 3.1 gives it a set `A`. The program does this in a loop and does not compute the relevant goods first. The new values of the four best goods are
    `16 v + 8`, `16 v + 4`, `16 v + 2` and `16 v + 1`, so ties are broken by the order in which the best goods are found and not by the numbers of the
    goods. The program adds, doubles and compares these new values, which are natural numbers. The theorem is for natural-number values. For values in
    other ordered types there is only the existence (`EFX.target4_ordered`).
20. **Free choices.** Where Algorithm 1 asks for a minimal claim, the program takes one with the fewest goods. In Step 1 of Proposition 7.4 it adds the
    goods of the pile one after another in the order of their numbers, as the paper does.

## The check

21. **The six theorems.** `Verify.lean` and `Judge.lean` compare the six theorems with `Spec.lean`. The definitions that `EFX.target4_runtime` uses are in the
    frozen files `Run/{Timed,Tests,Search,Solve}.lean`. In the control `A12` the numeral `10300000` in the bound means `10 ^ 12`, and the check has to
    reject it.
