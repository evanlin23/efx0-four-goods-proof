# The number of rounds, in Lean

This folder is a copy of `../lean` with two new theorems in `Lean4k/Rounds.lean`. The frozen files `Lean4k/Model.lean`,
`Lean4k/Statement.lean` and `Axioms.lean` are byte-identical to the release. `./setup.sh` sets up Lean and Mathlib, and `./check_rounds.sh` checks
everything.

| theorem | step | a run has fewer steps than |
|---|---|---|
| `EFX.target4_rounds` | any improvement: a regular pair with a larger key (Φ, Σ, \|C\|, −Λ) | `keys n` = (n+1)·(15n+1)·n(n+1)/2 |
| `EFX.target4_rounds_cubic` | a climbing improvement: Σ does not fall | `cubic n` = (15n+1)·n(n+1)/2 |

## The statements

Let `I` be an instance with n > 0 agents, each with at most four relevant goods. Then there is a reduced instance `J` (Lemmas 1.1 and 1.2), whose
agents and goods are agents and goods of `I`, such that

1. there is a regular pair `(P, ∅)` to start from;
2. every regular pair whose state has no valid split has a step (`Core.improvement_exists`, `Core.climb_exists`);
3. every run of steps, however they are chosen, is shorter than the bound (`Core.run_lt`, `Core.climb_lt`);
4. from every regular pair some run reaches a state with a valid split (`Core.run_exists`), and every valid split `X` of a state of `J` gives an
   EFX₀ allocation of `I` that agrees with `X` on the agents and goods of `J`.

A *climbing* improvement (`Core.Climbs`) is a regular pair for which either Σ is larger and Φ is not smaller, or Φ and Σ are the same and
(|C|, −Λ) is lexicographically larger. By `Climbs.facts` it is an improvement, neither Φ nor Σ falls, and Φ changes only if Σ rises.

`Reduced I.v J ea eg` also says that strict comparisons between sums of values stay. If the reduction serves all agents, `J` has no agents and no
goods, and there are 0 steps.

## For the paper

The Lean theorem `EFX.target4` says that an EFX₀ allocation exists. Its proof is by contradiction from an optimal state and says nothing about the
number of steps. The theorem `EFX.target4_rounds` adds this. For an instance with n agents it gives a reduced instance with at most n agents. On
it, every regular state that has no valid split has an improvement, that is, a regular state with a commit system and a larger key
(Φ, Σ, |C|, −Λ). Every sequence of improvements has fewer than (n+1)(15n+1)·n(n+1)/2 = O(n⁴) steps, from any start and for any choice of the
improvements. So every sequence that goes on as long as it can ends in a valid split, and this gives an EFX₀ allocation of the original instance.
The theorem `EFX.target4_rounds_cubic` says that one can always choose an improvement for which Σ does not fall, and that a sequence of such
improvements has fewer than (15n+1)n(n+1)/2 = O(n³) steps. The restriction is needed for this argument, as an improvement with a larger Φ can
have a smaller Σ.

The theorems bound the number of rounds only. They do not bound the time of a round. Lean proves that an improvement exists, and does not give a
procedure that finds it. They also do not bound the time of the reduction and of the way back. The polynomial running time therefore rests on the
written analysis for these two parts.

The scale φ_i differs from the released proof. There φ_i is computed from the values of the goods, so Σ can take a number of values that depends on
the size of the input numbers. Here φ_i only numbers the at most 16 admissible bases of agent i in the same order, with consecutive integers and
with the same ties. So Σ takes at most 15n+1 values. The later lemmas use only the order of the bases and, for a mild agent, the values 0, 0 and 1 at
{b}, {c,d} and {a}. These are the same for both scales.

## Lean and the written proof (`../proof/ALGO_TARGET4.md`)

| text | Lean |
|---|---|
| regular state (Section 2) | `Core.TT P` |
| commit system C | `Core.CSys P C` |
| pair (P,C) with P regular | `Core.Reg (P, C)` |
| (P′,C′) has a larger key (Φ, Σ, \|C\|, −Λ) | `Core.KeyLt`; the key as a natural number is `Core.key`, without Φ `Core.keyS` |
| improvement | `Core.Improves` |
| climbing improvement (paper, Section 5.3 and Remark G.1) | `Core.Climbs` |
| the rounds | the steps of an `IsRun` |
| valid split (2.1) | `Core.IsSplit` |

The last round of the text only finds the valid split and is not a step. A run has fewer steps than the bound, so the number of rounds with the
last one is at most the bound.

## Σ and Φ

*Can Σ fall?* For the improvements of the text's definition, yes. This example is checked by `python3 examples/sigma_falls.py` (part 2) and is not in Lean. Agents 1 and 2 are mild with
the values 20, 12, 11, 4 and the same top t, and their other goods are different. Agent 3 has the values 20, 18, 16, 15 on four other goods. In P the
bases are {b₁}, {t}, {a₃,b₃}, and in P′ they are {t}, {b₂,c₂}, {c₃,d₃}. Both states are regular. Φ rises by 1, but Σ changes by 1 + 1 − 5 = −3. So the
cubic bound is not a bound for all improvements. It is one for the improvements that the proof makes.

*The proof of the release* had one exchange for which only the rise of Φ was shown (`One.top`, `../lean/DEVIATIONS.md` row 15). A pair holder w in H gives
its whole base away and gets only {a_w}. This can lower φ_w by up to 3, while z_t gets a whole edge and the node gets {t}. Σ can really fall there. Part 1 of
`examples/sigma_falls.py` has a regular state with three agents, without a valid split, and in which no free agent can improve alone:

| agent | values of a, b, c, d | goods a, b, c, d | base | release | rerouted |
|---|---|---|---|---|---|
| z = z_t | 20, 12, 11, 4 | 0, 1, 2, 5 | {0} | {1,2} | {1} |
| w ∈ H | 20, 18, 16, 15 | 3, 1, 2, 4 | {1,2} | {3} | {3,2} |
| y, soft, the node | 20, 10, 9, 4 | 0, 3, 4, 6 | {3} | {0} | {0} |
| Φ, Σ | | | 1, 8 | 2, 7 | 1, 10 |

The step meets the conditions of `One.top` and `Run` of the release. The state also has better exchanges, among them the full arc of y, as good 4 is
in J. So the example shows that the step can lower Σ. It does not show that a given algorithm would choose it here. The script writes the definitions
again in Python, so it is a check of one example outside Lean. In this folder the exchange is rerouted (`run_top_false` in `S8/Run.lean`), as in the text's 4.1(b). Every member of H on
the walk keeps one good k of its base and gets {t_q,k}, z_t falls to {b}, and the node gets {t}. By 3.4(b) no member of H loses φ, and w rises. So Σ
rises and Φ does not fall.

*Φ is constant while Σ is* (`Phi_eq` in `S7/L7_4.lean`). In an exchange without kind (iii), Φ′ > Φ gives Σ′ > Σ. Together these show that every
improvement the Lean proof makes is climbing. The bound |C| ≤ Λ ≤ n−1 is `nC_le` and `Lam_lt`.

## Changes to the released proof

* **Scale.** The released `phi` uses the values themselves and is not bounded. It is now called `phi0`. The new `phi` numbers the admissible bases
  by consecutive integers in the order of `phi0`, as in Remark G.1 of the paper. `phi_range` shows that it has at most 16 values, and
  `phi_mild` that a mild agent still has φ({b}) = φ({c,d}) = 0 and φ({a}) = 1. All later lemmas of the release hold for this scale unchanged.
* **Better.** `Better2` was "(Φ, Σ) rises lexicographically". It is now "Σ rises and Φ does not fall". So "no improvement" is a weaker hypothesis, and
  every exchange of the proof had to be shown to be a climbing improvement.
* **Rerouting**, as above. For it `Kind` has one more kind, `pathH`.
* **Contradiction from one state.** `Ctx` said that no state at all has a valid split. The proof uses this only for the state in hand, so `Ctx.ns` now
  says just that. This is what makes statement 2 possible.
* `S1/L1_1`, `S1/L1_2`, `S2/L2_1` state more of what their proofs show, namely how the allocation of the reduced instance is carried back.

## What is not covered

* The time of one round. Lean shows that an improvement exists, not how to find it. `climb_exists` is a proof by contradiction.
* The cost of the reduction and of the way back.
* That the steps of the text, as written, are the improvements of Lean. The list of differences is `../lean/DEVIATIONS.md`. Row 15 is changed
  here as described above.
