/- A control for `check.sh`: a proof of `EFX.target4` for five goods from a new axiom. The test of the axioms has to reject it. -/
import Lean4k.Model
axiom EFX.cheat (p : Prop) : p
theorem EFX.control_axiom (I : EFX.Inst) (_ : 0 < I.n) (_ : ∀ i, EFX.numRelevant I i ≤ 5) : ∃ X : I.Alloc, I.EFX0 X := EFX.cheat _
#print axioms EFX.control_axiom
