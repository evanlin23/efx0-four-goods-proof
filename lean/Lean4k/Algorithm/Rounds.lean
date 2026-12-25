import Lean4k.Algorithm.Key
import Lean4k.Main
/-! # Algorithm: a state without a valid split has an improvement, and runs are short -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- the bound for the number of rounds -/
def cubic (n : ℕ) : ℕ := (15 * n + 1) * n * (n + 1) / 2

theorem cubic_eq (n : ℕ) : cubic n = (15 * n + 1) * (n * (n + 1) / 2) := by
  unfold cubic
  rw [mul_assoc, Nat.mul_div_assoc _ (Nat.even_mul_succ_self n).two_dvd]

variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- **every regular pair whose state has no valid split has an improvement** -/
theorem improvement_exists [Nonempty A] (s : State A G × (A → Option A)) (hs : I.Reg s) (hns : ¬ I.HasSplit s.1) : ∃ s', I.Improves s s' := by
  by_contra hno
  push Not at hno
  exact hns (I.optimal_split s.1 s.2 ⟨hs.1, hs.2, fun P' C' h1 h2 hb => hno (P', C') ⟨⟨h1, h2⟩, hb⟩⟩)

theorem IsRun.reg {I : Core A G} {k : ℕ} {s : ℕ → State A G × (A → Option A)} (h : I.IsRun k s) (i : ℕ) (hi : i ≤ k) : I.Reg (s i) := by
  cases i with
  | zero => exact h.1
  | succ i => exact (h.2 i hi).1

/-- **every run of improvements has fewer than `cubic n` steps** -/
theorem run_lt [Nonempty A] (k : ℕ) (s : ℕ → State A G × (A → Option A)) (h : I.IsRun k s) : k < cubic (Fintype.card A) := by
  have key : ∀ i, i ≤ k → i ≤ I.keyS (s i).1 (s i).2 := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have h1 := h.reg i (by omega)
      have h2 := h.2 i hi
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (I.keyS_mono _ _ _ _ h1.1 h1.2 h2.1.1 h2.2))
  have hr := h.reg k le_rfl
  rw [cubic_eq]
  exact (key k le_rfl).trans_lt (I.keyS_lt _ _ hr.1 hr.2)

/-- from every regular pair a run reaches a state with a valid split -/
theorem run_exists [Nonempty A] (s₀ : State A G × (A → Option A)) (h₀ : I.Reg s₀) :
    ∃ k s, s 0 = s₀ ∧ I.IsRun k s ∧ I.HasSplit (s k).1 := by
  classical
  by_contra hno
  push Not at hno
  have long : ∀ k, ∃ s, s 0 = s₀ ∧ I.IsRun k s := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => s₀, rfl, h₀, fun i hi => absurd hi (by omega)⟩
    | succ k ih =>
      obtain ⟨s, h1, h2⟩ := ih
      obtain ⟨s', hs'⟩ := I.improvement_exists _ (h2.reg k le_rfl) (hno k s h1 h2)
      refine ⟨fun i => if i ≤ k then s i else s', by simpa using h1, by simpa using h2.1, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik; simpa using hs'
      · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, if_true]; exact h2.2 i (by omega)
  obtain ⟨s, _, h⟩ := long (cubic (Fintype.card A))
  exact lt_irrefl _ (I.run_lt _ s h)

end Core
end EFX.K4
