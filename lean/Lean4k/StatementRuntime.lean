import Lean4k.Statement
import Lean4k.Run.CostSolve
/-!
# The running time (Section 8, frozen)

`EFX.K4.Run.solve` (`Run/Solve.lean`) is the whole algorithm: the reduction of Lemma 3.1, the start state, the improvements of Algorithm 1 and the
handing out of the leftover goods. It can be run. Its result has the allocation (`val`) and the number of elementary steps (`steps`), in the cost
model of `Run/Timed.lean`. To trust the statement, read `Model.lean`, `Run/Timed.lean`, `Run/Tests.lean`, `Run/Search.lean` and `Run/Solve.lean`.
-/
set_option autoImplicit false

/-- If every agent has at most four goods of positive value, then the algorithm finds an EFX₀ allocation of all goods, in at most
`10300000 ((n+1)⁸ + (n+1)⁵ (m+1))` steps for `n` agents and `m` goods. -/
theorem EFX.target4_runtime (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) :
    I.EFX0 (EFX.K4.Run.solve I hn).val.fn ∧
    (EFX.K4.Run.solve I hn).steps ≤ 10300000 * ((I.n + 1) ^ 8 + (I.n + 1) ^ 5 * (I.m + 1)) :=
  ⟨EFX.K4.efx0_of I _ (EFX.K4.Run.solve_ok hn I.v (EFX.K4.atMost4_of I h)), EFX.K4.Run.solve_steps I hn⟩
