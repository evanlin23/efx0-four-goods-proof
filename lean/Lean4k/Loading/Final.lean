import Lean4k.Trades.Score
import Lean4k.States.Exist
/-! # Section 6: Definition 6.1 (full systems) and the choice of `Y` and `F`

`Final P F` says that no change of Table 1 is an improvement of `(P, F)`. This holds for the state `Y` and the full system `F` that the paper chooses
before Definition 6.2, and Sections 6 and 7 use nothing else about them. -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- a valid state with a full system for which Row 1 is not possible -/
def Calm (P : State A G) (F : Sys A G) : Prop := I.Good (P, F) ∧ I.NoOwn P
/-- a valid state with a full system for which Table 1 has no improvement -/
def Final (P : State A G) (F : Sys A G) : Prop := I.Good (P, F) ∧ ∀ C, ¬ I.Improves (P, F) C

variable {I} {P : State A G} {F : Sys A G}
/-- no agent is full: a full system -/
theorem fullSys_none (P : State A G) : I.FullSys P (fun _ => none) := by constructor <;> simp
theorem Calm.noGain (h : I.Calm P F) : I.NoGain P := ⟨h.1.1, h.2⟩
theorem Final.calm (h : I.Final P F) : I.Calm P F := by
  have hP := h.1.1
  have hO : I.NoOwn P := fun m T hm hT hH hs hc => by
    have := own_valid hP m T hm hT hH hs hc
    exact h.2 _ ⟨.own P F m T hm hT hH hs hc, ⟨this.1, fullSys_none _⟩, .inl this.2⟩
  exact ⟨h.1, hO⟩
/-- Rows 2 to 5 -/
theorem Final.no_raise (h : I.Final P F) {P' : State A G} {σ : Equiv.Perm A} {S : A → Finset G} (ht : I.Trade P σ S P') : I.tot P' ≤ I.tot P := by
  by_contra hlt
  exact h.2 _ ⟨.raise P P' F σ S ht (not_le.1 hlt), ⟨ht.valid h.1.1 h.calm.2, fullSys_none _⟩, .inl (not_le.1 hlt)⟩
/-- Row 6 -/
theorem Final.no_lead (h : I.Final P F) {P' : State A G} {σ : Equiv.Perm A} {S : A → Finset G} (ht : I.Trade P σ S P')
    (hF : I.FullSys P' F) : I.nL P ≤ I.nL P' := by
  by_contra hlt
  have hN := h.calm.noGain
  have e := (ht.score hN (h.no_raise ht)).symm
  exact h.2 _ ⟨.lead P P' F σ S ht e (not_le.1 hlt), ⟨ht.valid hN.valid hN.own, hF⟩, .inr ⟨e, .inr ⟨rfl, not_le.1 hlt⟩⟩⟩
/-- one more agent is full -/
theorem nF_update (F : Sys A G) (f : A) (y : A × Finset G) (hf : F f = none) : nF F < nF (Function.update F f (some y)) := by
  refine card_lt_card ⟨fun m hm => ?_, fun h' => ?_⟩
  · rw [mem_filter] at hm ⊢
    refine ⟨hm.1, ?_⟩
    rw [Function.update_of_ne]
    · exact hm.2
    · rintro rfl; rw [hf] at hm; simp at hm
  · have := h' (mem_filter.2 ⟨mem_univ f, by simp⟩)
    rw [mem_filter, hf] at this; simp at this
/-- Row 7 -/
theorem Final.no_spare (h : I.Final P F) {P' : State A G} {σ : Equiv.Perm A} {S : A → Finset G} (ht : I.Trade P σ S P')
    (f x : A) (T : Finset G) (hf : F f = none) : ¬ I.FullSys P' (Function.update F f (some (x, T))) := fun hF => by
  have hN := h.calm.noGain
  have e := (ht.score hN (h.no_raise ht)).symm
  exact h.2 _ ⟨.spare P P' F σ S f x T ht e hf, ⟨ht.valid hN.valid hN.own, hF⟩, .inr ⟨e, .inl (nF_update F f _ hf)⟩⟩
/-- Row 8 -/
theorem Final.no_full (h : I.Final P F) (v x : A) (T : Finset G) (hv : I.Middle P v) (hF : F v = none) :
    ¬ I.FullSys P (Function.update F v (some (x, T))) := fun h' =>
  h.2 _ ⟨.full P F v x T hv hF, ⟨h.1.1, h'⟩, .inr ⟨rfl, .inl (nF_update F v _ hF)⟩⟩
/-- the configurations with the largest measure exist and have no improvement -/
theorem final_exists : ∃ P F, I.Final P F := by
  classical
  obtain ⟨P₀, h₀⟩ := I.valid_exists
  let f : Conf A G → ℕ ×ₗ ℕ ×ₗ ℕ := fun C => toLex (I.tot C.1, toLex (nF C.2, Fintype.card A - I.nL C.1))
  obtain ⟨C, hC, hmax⟩ := (univ.filter fun C : Conf A G => I.Good C).exists_max_image f
    ⟨(P₀, fun _ => none), by simp only [mem_filter, mem_univ, true_and]; exact ⟨h₀, fullSys_none _⟩⟩
  simp only [mem_filter, mem_univ, true_and] at hC hmax
  refine ⟨C.1, C.2, hC, fun C' h' => ?_⟩
  refine absurd (hmax C' h'.2.1) (not_le.2 ?_)
  have hn : I.nL C.1 ≤ Fintype.card A := card_le_univ _
  simp only [f, Prod.Lex.toLex_lt_toLex]
  rcases h'.2.2 with h | ⟨h, h2 | ⟨h2, h3⟩⟩
  · exact .inl h
  · exact .inr ⟨h, .inl h2⟩
  · exact .inr ⟨h, .inr ⟨h2, by change I.nL C'.1 < I.nL C.1 at h3; change Fintype.card A - I.nL C.1 < Fintype.card A - I.nL C'.1; omega⟩⟩

end Core
end EFX.K4
