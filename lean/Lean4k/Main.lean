import Lean4k.Reduction.Reduce
import Lean4k.Remaining.Finish
import Lean4k.Run.SolveOk
/-!
# Theorem 1.1

`theorem1` is the proof of Section 7, from the reduction and a state for which Table 1 has no improvement. `main` takes the allocation that the
algorithm of Section 8 finds (`Run/Solve.lean`).
-/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- the theorem for finite types -/
theorem theorem1 (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (v : A → G → ℕ)
    (h4 : AtMost4 v) : ∃ X : G → A, EFX0G v X := by
  obtain ⟨A', G', _, _, _, _, J, ea, eg, hJ, hne, _⟩ := reduce _ A G v rfl h4
  obtain ⟨X, hX⟩ : ∃ X : G' → A', EFX0G J.v X := by
    rcases hne with hA | ⟨hA, hG⟩
    · have : Nonempty A' := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨P, F, hF⟩ := J.final_exists
      obtain ⟨X, hX⟩ := hF.finish
      exact ⟨X, J.finish_efx P hF.1.1.toIsState X hX⟩
    · exact ⟨fun g => hG.elim g, fun i => hA.elim i⟩
  obtain ⟨Y, hY, _⟩ := hJ.back X hX
  exact ⟨Y, hY⟩

/-- an allocation of the model from `EFX0G` -/
theorem efx0_of (I : EFX.Inst) (X : I.Alloc) (hX : EFX0G I.v X) : I.EFX0 X := by
  intro i j hij g hg
  have := hX i j hij g hg
  simp only [EFX.Inst.bundleVal, finSum_eq, ← Finset.sum_filter]
  convert this using 2
  · ext x; simp [and_comm, eq_comm]
  · ext x; simp

theorem atMost4_of (I : EFX.Inst) (h : ∀ i, EFX.numRelevant I i ≤ 4) : AtMost4 I.v := fun i => by
  have := h i
  rwa [EFX.numRelevant, finSum_eq, ← Finset.card_filter] at this

/-- the allocation of the algorithm, in the model -/
theorem main (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) : ∃ X : I.Alloc, I.EFX0 X := by
  exact ⟨_, efx0_of I _ (Run.solve_ok hn I.v (atMost4_of I h))⟩

end EFX.K4
