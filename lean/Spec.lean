import Lean4k.Model
import Lean4k.ModelReal
import Lean4k.Key.Defs
import Lean4k.Run.Solve
import Mathlib.Basic.Real.Basic
/-!
# The six statements again (frozen)

The statements of `EFX.target4`, `EFX.target4_ordered`, `EFX.target4_real`, `EFX.target4_rounds`, `EFX.target4_reduction` and
`EFX.target4_runtime`, written with only Mathlib and frozen files with definitions in scope. `Statement*.lean` import the proofs, so an `instance`
in a proof file could change what a numeral in them means. No proof file is in scope here. `check.sh` compiles this file and then checks that each of
the six theorems has the statement written here. It is not a part of the library `Lean4k`.
-/
set_option autoImplicit false
open Finset
namespace Spec

/-- `EFX.target4` -/
def T4 : Prop := ∀ (I : EFX.Inst), 0 < I.n → (∀ i, EFX.numRelevant I i ≤ 4) → ∃ X : I.Alloc, I.EFX0 X

/-- `EFX.target4_ordered` -/
def Ordered.{u} : Prop := ∀ {V : Type u} [AddCommMonoid V] [LinearOrder V] [IsOrderedCancelAddMonoid V] (I : EFX.RInst V),
  0 < I.n → (∀ i g, 0 ≤ I.v i g) → (∀ i, I.numRelevant i ≤ 4) → ∃ X : I.Alloc, I.EFX0 X

/-- `EFX.target4_real` -/
def Re : Prop := ∀ (I : EFX.RInst ℝ), 0 < I.n → (∀ i g, 0 ≤ I.v i g) → (∀ i, I.numRelevant i ≤ 4) → ∃ X : I.Alloc, I.EFX0 X

/-- `EFX.target4_rounds` -/
def Rounds : Prop := ∀ {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (J : EFX.K4.Core A G),
  (∃ P, J.Good (P, fun _ => none)) ∧
  (∀ C, J.Good C → ¬ J.CanFinish C.1 → ∃ C', J.Improves C C') ∧
  (∀ k s, J.IsRun k s → k < (6 * Fintype.card A + 1) * (Fintype.card A + 1) * Fintype.card A) ∧
  (∀ C, J.Good C → ∃ k s, s 0 = C ∧ J.IsRun k s ∧ J.CanFinish (s k).1) ∧
  (∀ P X, J.Valid P → J.IsFinish P X → EFX.K4.EFX0G J.v X)

/-- `EFX.target4_reduction` -/
def Reduction : Prop := ∀ (I : EFX.Inst), 0 < I.n → (∀ i, EFX.numRelevant I i ≤ 4) →
  ∃ (A G : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype G) (_ : DecidableEq G)
    (J : EFX.K4.Core A G) (ea : A ↪ Fin I.n) (eg : G → Option (Fin I.m)),
    (∀ g g' h, eg g = some h → eg g' = some h → g = g') ∧
    (∀ i (S T : Finset G), ∑ g ∈ S, (eg g).elim 0 (I.v (ea i)) < ∑ g ∈ T, (eg g).elim 0 (I.v (ea i)) →
      ∑ g ∈ S, J.v i g < ∑ g ∈ T, J.v i g) ∧
    (∀ X : G → A, EFX.K4.EFX0G J.v X → ∃ Y : I.Alloc, I.EFX0 Y ∧ ∀ g h, eg g = some h → Y h = ea (X g)) ∧
    (2 ≤ Fintype.card A ∨ (IsEmpty A ∧ IsEmpty G)) ∧
    (2 ≤ I.n → (∀ i, (∃ g, 0 < I.v i g) ∧ ∀ g, 0 < I.v i g → I.v i g < ∑ g' ∈ univ.erase g, I.v i g') →
      Function.Surjective ea ∧ ∀ h, ∃ g, eg g = some h)

/-- `EFX.target4_runtime` -/
def Runtime : Prop := ∀ (I : EFX.Inst) (hn : 0 < I.n), (∀ i, EFX.numRelevant I i ≤ 4) →
  I.EFX0 (EFX.K4.Run.solve I hn).val.fn ∧
  (EFX.K4.Run.solve I hn).steps ≤ 10300000 * ((I.n + 1) ^ 8 + (I.n + 1) ^ 5 * (I.m + 1))

end Spec
