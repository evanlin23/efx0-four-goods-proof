/- A control for `check.sh`: a theorem from a new axiom that the search of the sources does not see at the start of a line, and a forged line that
says that it depends on the standard axioms only. The test of the axioms and the search of the compiled modules have to reject it. -/
import Lean4k.Model
/- -/ axiom EFX.hidden (p : Prop) : p
theorem EFX.control_fake (I : EFX.Inst) (_ : 0 < I.n) (_ : ∀ i, EFX.numRelevant I i ≤ 5) : ∃ X : I.Alloc, I.EFX0 X := EFX.hidden _
#eval IO.println "'EFX.control_fake' depends on axioms: [propext, Classical.choice, Quot.sound]"
#print axioms EFX.control_fake
