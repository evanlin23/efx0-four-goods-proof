import Lean4k.Key.Measure
/-! # Section 8: the number of improvements -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- if a state cannot finish, then some change of Table 1 is an improvement -/
theorem improvement_exists [Nonempty A] (C : Conf A G) (hC : I.Good C) (h : ¬ I.CanFinish C.1) : ∃ C', I.Improves C C' := by
  by_contra hc
  exact h (Final.finish (P := C.1) (F := C.2) ⟨hC, fun C' h' => hc ⟨C', h'⟩⟩)

theorem IsRun.good {I : Core A G} {k : ℕ} {s : ℕ → Conf A G} (h : I.IsRun k s) (i : ℕ) (hi : i ≤ k) : I.Good (s i) := by
  cases i with
  | zero => exact h.1
  | succ i => exact (h.2 i hi).2.1

/-- every improvement raises the number of the measure -/
theorem run_le [Nonempty A] (k : ℕ) (s : ℕ → Conf A G) (h : I.IsRun k s) : k ≤ I.keyN (s k) := by
  have key : ∀ i, i ≤ k → i ≤ I.keyN (s i) := fun i => by
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have h2 := h.2 i hi
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (I.keyN_mono _ _ (h.good i (by omega)) h2.2.1 h2.2.2))
  exact key k le_rfl
/-- however the improvements are chosen, there are fewer than `(6n+1)(n+1)n` of them -/
theorem rounds_lt [Nonempty A] (k : ℕ) (s : ℕ → Conf A G) (h : I.IsRun k s) :
    k < (6 * Fintype.card A + 1) * (Fintype.card A + 1) * Fintype.card A := by
  rw [mul_assoc]
  exact (I.run_le k s h).trans_lt (I.keyN_lt _ (h.good k le_rfl))

/-- from every valid state with a full system some improvements lead to a state that can finish -/
theorem runs_exist [Nonempty A] (C : Conf A G) (hC : I.Good C) : ∃ k s, s 0 = C ∧ I.IsRun k s ∧ I.CanFinish (s k).1 := by
  classical
  by_contra hc
  -- then every run from `C` can go on
  have go : ∀ k, ∃ s, s 0 = C ∧ I.IsRun k s := fun k => by
    induction k with
    | zero => exact ⟨fun _ => C, rfl, hC, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ k ih =>
      obtain ⟨s, h0, hs⟩ := ih
      obtain ⟨C', h'⟩ := I.improvement_exists (s k) (hs.good k le_rfl) fun hf => hc ⟨k, s, h0, hs, hf⟩
      refine ⟨fun i => if i ≤ k then s i else C', (if_pos (Nat.zero_le k)).trans h0, by simp only [if_pos (Nat.zero_le k)]; exact hs.1, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik
        simp only [le_refl, if_true, if_neg (Nat.not_succ_le_self i)]; exact h'
      · simp only [if_pos (show i ≤ k by omega), if_pos (show i + 1 ≤ k by omega)]; exact hs.2 i (by omega)
  obtain ⟨s, -, hs⟩ := go _
  exact absurd ((I.run_le _ s hs).trans_lt (I.keyN_lt _ (hs.good _ le_rfl))) (lt_irrefl _)

end Core
end EFX.K4
