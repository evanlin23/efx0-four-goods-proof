import Lean4k.Model
import Lean4k.Main
/-!
# The target theorem (this file and `Model.lean` are frozen)

To trust it, read `Model.lean` and the statement below, and run `./check.sh`. Nothing else has to be read.
`0 < I.n` is needed: with goods but no agents there is no allocation.
-/
set_option autoImplicit false

theorem EFX.target4 (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) : ∃ X : I.Alloc, I.EFX0 X :=
  EFX.K4.main I hn h
