import Lean4k.Reduction.Critical
import Lean4k.MainAgents.Step
/-! # Theorem 1.1 from the reduction and a regular state with the largest key -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- the theorem for finite types -/
theorem theorem1 (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (v : A → G → ℕ)
    (h4 : AtMost4 v) : ∃ X : G → A, EFX0G v X := by
  obtain ⟨A', G', _, _, _, _, J, ea, eg, hJ, hne⟩ := reduce _ A G v rfl h4
  obtain ⟨X, hX⟩ : ∃ X : G' → A', EFX0G J.v X := by
    by_cases hA : Nonempty A'
    · obtain ⟨P, hO⟩ := J.optimal_exists
      obtain ⟨X, hX⟩ := J.optimal_split P hO
      exact ⟨X, J.split_efx P X hX.1 hX.2⟩
    · have hA' := not_nonempty_iff.1 hA
      have hG : IsEmpty G' := hne.resolve_left hA
      exact ⟨fun g => hG.elim g, fun i => hA'.elim i⟩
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

/-- back to the model -/
theorem main (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) : ∃ X : I.Alloc, I.EFX0 X := by
  have : Nonempty (Fin I.n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X, hX⟩ := theorem1 (Fin I.n) (Fin I.m) I.v (atMost4_of I h)
  exact ⟨X, efx0_of I X hX⟩

end EFX.K4
