import Lean4k.Exch
import Lean4k.S4.L4_6
/-! # 5.1: who can own a claim -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- no good of `B_o ∪ J` is needed if `o` is free -/
theorem not_needed (P : State A G) (hP : I.Valid P) (o : A) (ho : I.Free P o) (g : G) (hg : g ∈ P o ∪ J P) : ¬ I.Needed P g :=
  I.loose_not_needed P hP g ((mem_union.1 hg).elim (fun h => Or.inr ⟨o, ho, h⟩) Or.inl)

/-- **5.1** -/
theorem claim_owner (P : State A G) (hP : I.TT P) (o x : A) (T : Finset G) (ho : I.Free P o) (h : I.Claim P o x T) :
    ¬ I.InU P x ∧ 2 ≤ T.card := by
  have h2 : 2 ≤ T.card := by
    by_contra hc
    have h0 := card_pos.2 (I.edge_nonempty x _ T h.2.1.1)
    obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
    exact I.not_needed P hP.valid o ho g (h.2.2.1 (mem_singleton_self g)) ⟨x, h.2.1.1⟩
  refine ⟨fun hU => ?_, h2⟩
  have := ((I.inU_facts P x hU).2.2.2.2 T).1 h.2.1
  rw [this] at h2; simp at h2

theorem hard_not_U (P : State A G) (x : A) (T : Finset G) (h : I.Hard P x T) (h2 : 2 ≤ T.card) : ¬ I.InU P x := fun hU => by
  have := ((I.inU_facts P x hU).2.2.2.2 T).1 h
  rw [this] at h2; simp at h2

/-- a hard edge makes its owner live -/
theorem hard_live (P : State A G) (x : A) (T : Finset G) (h : I.Hard P x T) : I.Live P x := fun hs => I.no_edge_safe x _ T hs h.1

/-- the owner of a hard edge with two or more goods is frozen, in S, or in Q -/
theorem hard_owner (P : State A G) (hP : I.TT P) (x : A) (T : Finset G) (h : I.Hard P x T) (h2 : 2 ≤ T.card) :
    I.Frozen P x ∨ I.InS P x ∨ I.InQ P x := by
  have hU := I.hard_not_U P x T h h2
  have hl := I.hard_live P x T h
  by_cases hf : I.Frozen P x
  · exact Or.inl hf
  right
  have hne : P x ≠ ∅ := fun h0 => by
    have hE := h.1
    rw [h0] at hE
    have := I.edge_low x ∅ T (Or.inl rfl) hE; omega
  have hpos := card_pos.2 (nonempty_iff_ne_empty.2 hne)
  by_cases h1 : (P x).card = 1
  · exact Or.inl ⟨hf, hl, h1, fun hs => hU (Or.inl hs)⟩
  · exact Or.inr (I.tab_of_live x _ (hP.adm x) (by omega) hl fun hk => hU (Or.inr hk))

end Core
end EFX.K4
