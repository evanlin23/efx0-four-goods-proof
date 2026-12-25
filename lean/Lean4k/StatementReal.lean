import Lean4k.ModelReal
import Lean4k.Statement
import Lean4k.Reduction.Values
import Mathlib.Basic.Real.Basic
/-!
# The target theorem for real values, and for values in any ordered type (this file and `ModelReal.lean` are frozen)

To trust it, read `ModelReal.lean` and the two statements below, and run `./check.sh`. Nothing else has to be read.
`V` is any linearly ordered cancellative commutative monoid: a commutative addition with `0`, and a linear order with
`a + c ≤ b + c ↔ a ≤ b`. Examples are `ℕ`, `ℚ`, `ℝ` and `ℝ≥0`. All values have to be nonnegative.
`0 < I.n` is needed: with goods but no agents there is no allocation.
-/
set_option autoImplicit false

/-- If every agent has at most four goods of positive value, then there is an EFX₀ allocation; values in any ordered type `V`. -/
theorem EFX.target4_ordered {V : Type*} [AddCommMonoid V] [LinearOrder V] [IsOrderedCancelAddMonoid V] (I : EFX.RInst V)
    (hn : 0 < I.n) (hv : ∀ i g, 0 ≤ I.v i g) (h : ∀ i, I.numRelevant i ≤ 4) : ∃ X : I.Alloc, I.EFX0 X :=
  let ⟨w, hw, hX⟩ := EFX.K4.exists_nat_instance I hv
  let ⟨X, hE⟩ := EFX.target4 ⟨I.n, I.m, w⟩ hn fun i => (hw i).trans_le (h i)
  ⟨X, (hX X).1 hE⟩

/-- If every agent has at most four goods of positive value, then there is an EFX₀ allocation; nonnegative real values. -/
theorem EFX.target4_real (I : EFX.RInst ℝ) (hn : 0 < I.n) (hv : ∀ i g, 0 ≤ I.v i g) (h : ∀ i, I.numRelevant i ≤ 4) :
    ∃ X : I.Alloc, I.EFX0 X :=
  EFX.target4_ordered I hn hv h
