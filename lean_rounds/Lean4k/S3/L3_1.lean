import Lean4k.S2.L2_3
/-! # Lemma 3.1: staying in TT* -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- **Lemma 3.1.** -/
theorem lemma3_1 (P P' : State A G) (hP : I.TT P) (hv : I.Valid P') (ha : ∀ i, I.Adm i (P' i))
    (ht : ∀ t, I.LowT P t → ∃ m, P' m = {t} ∧ I.a m = t ∧ (I.Zt P m ∨ I.Low P m))
    (hl : ∀ i, I.Low P' i → ¬ I.Low P i → I.Zt P i ∧ I.LowT P (I.a i)) : I.TT P' := by
  refine ⟨hv, ha, fun i hi => ?_⟩
  have : I.LowT P (I.a i) := by
    by_cases h : I.Low P i
    · exact ⟨i, h, rfl⟩
    · exact (hl i hi h).2
  obtain ⟨m, h1, h2, h3⟩ := ht _ this
  exact ⟨m, ⟨h3.elim (·.1) (·.1), by rw [h1, h2]⟩, h2⟩

end Core
end EFX.K4
