import Lean4k.MainAgents.Step
import Lean4k.Key.Count
/-! # Remark (1): improvements lead from every regular state to a split, and there are few of them -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- **every regular state without a split has an improvement** -/
theorem improvement_exists [Nonempty A] (P : State A G) (hP : I.Regular P) (hns : ¬ I.HasSplit P) : ∃ P', I.Improves P P' := by
  by_contra hno
  push Not at hno
  exact hns (I.optimal_split P ⟨hP, fun P' h hb => hno P' ⟨h, hb⟩⟩)

/-- from every regular state improvements lead to a state with a split -/
theorem rounds_exist [Nonempty A] (P₀ : State A G) (h₀ : I.Regular P₀) : ∃ k s, s 0 = P₀ ∧ I.IsRounds k s ∧ I.HasSplit (s k) := by
  classical
  by_contra hno
  push Not at hno
  have long : ∀ k, ∃ s, s 0 = P₀ ∧ I.IsRounds k s := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => P₀, rfl, h₀, fun i hi => absurd hi (by omega)⟩
    | succ k ih =>
      obtain ⟨s, h1, h2⟩ := ih
      obtain ⟨s', hs'⟩ := I.improvement_exists _ (h2.reg k le_rfl) (hno k s h1 h2)
      refine ⟨fun i => if i ≤ k then s i else s', by simpa using h1, by simpa using h2.1, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik; simpa using hs'
      · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, if_true]; exact h2.2 i (by omega)
  obtain ⟨s, _, h⟩ := long _
  exact lt_irrefl _ (I.rounds_lt _ s h)

end Core
end EFX.K4
