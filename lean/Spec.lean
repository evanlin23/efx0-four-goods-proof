import Lean4k.Model
import Lean4k.ModelReal
import Lean4k.States.Basic
import Mathlib.Basic.Real.Basic
/-!
# The five statements again (frozen)

The statements of `EFX.target4`, `EFX.target4_ordered`, `EFX.target4_real`, `EFX.target4_rounds` and `EFX.target4_reduction`, written with only
Mathlib and frozen files with definitions in scope. `Statement*.lean` import the proofs, so an `instance` in a proof file could change what a
numeral in them means. No proof file is in scope here. `check.sh` compiles this file and then checks that each of the five theorems has the
statement written here. It is not a part of the library `Lean4k`.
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
  (∃ P, J.Reg (P, fun _ => none)) ∧
  (∀ s, J.Reg s → ¬ J.HasSplit s.1 → ∃ s', J.Improves s s') ∧
  (∀ k s, J.IsRun k s → k < (15 * Fintype.card A + 1) * Fintype.card A * (Fintype.card A + 1) / 2) ∧
  (∀ s₀, J.Reg s₀ → ∃ k s, s 0 = s₀ ∧ J.IsRun k s ∧ J.HasSplit (s k).1) ∧
  (∀ P X, J.IsSplit P X → EFX.K4.EFX0G J.v X)

/-- `EFX.target4_reduction` -/
def Reduction : Prop := ∀ (I : EFX.Inst), 0 < I.n → (∀ i, EFX.numRelevant I i ≤ 4) →
  ∃ (A G : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype G) (_ : DecidableEq G)
    (J : EFX.K4.Core A G) (ea : A ↪ Fin I.n) (eg : G ↪ Fin I.m),
    (∀ i (S T : Finset G), ∑ g ∈ S, I.v (ea i) (eg g) < ∑ g ∈ T, I.v (ea i) (eg g) → ∑ g ∈ S, J.v i g < ∑ g ∈ T, J.v i g) ∧
    (∀ X : G → A, EFX.K4.EFX0G J.v X → ∃ Y : I.Alloc, I.EFX0 Y ∧ ∀ g, Y (eg g) = ea (X g)) ∧
    (Nonempty A ∨ IsEmpty G) ∧
    ((∀ i, (∃ g, 0 < I.v i g) ∧ ∀ g, 0 < I.v i g → I.v i g < ∑ g' ∈ univ.erase g, I.v i g') →
      Function.Surjective ea ∧ Function.Surjective eg)

end Spec
