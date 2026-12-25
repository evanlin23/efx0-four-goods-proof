import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Data.Fintype.Basic
/-!
# The model with values in an ordered type (trusted base)

This is `Model.lean` with the natural numbers replaced by a type `V` of values, for example `V = ℝ`. `V` needs an addition and a
linear order. That values are nonnegative is a hypothesis of the theorems, not a part of the model.
`EFX.K4.efx0_nat` and `EFX.K4.numRelevant_nat` in `Reduction/Values.lean` prove that for `V = ℕ` it is the same model as `Model.lean`.
-/
set_option autoImplicit false
open Finset
namespace EFX

/-- An additive fair-division instance: `n` agents, `m` goods, and the value `v i g` of the good `g` for the agent `i`. -/
structure RInst (V : Type*) where
  n : ℕ
  m : ℕ
  v : Fin n → Fin m → V

namespace RInst
variable {V : Type*} [AddCommMonoid V] [LinearOrder V] (I : RInst V)

/-- A complete allocation says for every good which agent owns it. -/
abbrev Alloc := Fin I.m → Fin I.n

/-- The value of a set `S` of goods for agent `i` is the sum of the values of its goods. -/
def value (i : Fin I.n) (S : Finset (Fin I.m)) : V := ∑ g ∈ S, I.v i g

/-- The bundle `X_j`: the set of goods that agent `j` owns. -/
def bundle (X : I.Alloc) (j : Fin I.n) : Finset (Fin I.m) := {g | X g = j}

/-- Strong EFX₀: for all `i ≠ j` and every good `g ∈ X_j`, `v_i(X_j \ {g}) ≤ v_i(X_i)`. -/
def EFX0 (X : I.Alloc) : Prop :=
  ∀ i j : Fin I.n, i ≠ j → ∀ g : Fin I.m, X g = j → I.value i ((I.bundle X j).erase g) ≤ I.value i (I.bundle X i)

/-- `|R_i|`: the number of goods with positive value for agent `i`. -/
def numRelevant (i : Fin I.n) : ℕ := #{g | 0 < I.v i g}

end RInst
end EFX
