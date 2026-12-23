import Lean4k.Model
import Lean4k.S1.L1_2
import Lean4k.S2.L2_1
import Lean4k.S6.L6_1
import Lean4k.S6.L6_2
import Lean4k.S8.Path
/-! # Section 10: the theorem from the lemmas -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- the theorem for a `Core`: some state of TT* has a valid split -/
theorem core_split {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (I : Core A G) :
    ∃ P, I.TT P ∧ I.HasSplit P := by
  by_contra hno
  obtain ⟨P, C, hopt⟩ := I.optimal_exists
  have h : I.Ctx P C := ⟨hopt, fun P' h' hs => hno ⟨P', h', hs⟩⟩
  obtain ⟨F⟩ := I.frame_exists P C h
  exact I.path_contradiction P C h F (I.lemma6_2 P C h F)

/-- Theorem 1 for arbitrary finite types -/
theorem theorem1 (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (v : A → G → ℕ)
    (h4 : AtMost4 v) : ∃ X : G → A, EFX0G v X := by
  refine lemma1_1 (fun A G _ _ _ _ _ v h4 hc h0 => lemma1_2 (fun A G _ _ _ _ _ I => ?_) A G v h4 hc h0) A G v h4
  obtain ⟨P, hP, hs⟩ := core_split I
  exact I.lemma2_1 P hP.valid.toIsState hs

theorem finSum_eq : ∀ (k : ℕ) (f : Fin k → ℕ), EFX.finSum k f = ∑ i, f i
  | 0, _ => by simp [EFX.finSum]
  | k+1, f => by rw [EFX.finSum, finSum_eq k, Fin.sum_univ_castSucc]

/-- back to the model -/
theorem main (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) : ∃ X : I.Alloc, I.EFX0 X := by
  have : Nonempty (Fin I.n) := ⟨⟨0, hn⟩⟩
  obtain ⟨X, hX⟩ := theorem1 (Fin I.n) (Fin I.m) I.v (fun i => by
    have := h i
    rwa [EFX.numRelevant, finSum_eq, ← Finset.card_filter] at this)
  refine ⟨X, fun i j hij g hg => ?_⟩
  have := hX i j hij g hg
  simp only [EFX.Inst.bundleVal, finSum_eq, ← Finset.sum_filter]
  convert this using 2
  · ext x; simp [and_comm, eq_comm]
  · ext x; simp

end EFX.K4
