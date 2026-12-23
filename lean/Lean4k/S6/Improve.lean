import Lean4k.S5.L5_7
import Lean4k.S7.L7_4
/-! # When a new state is an exchange, and when it is an improvement -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the conditions F1 and Rule s follow if every frozen agent that changes hands its good on -/
theorem exch_of (P P' : State A G) (hst : I.IsState P') (hk : ∀ y, P' y ≠ P y → I.Kind P P' y)
    (hf : ∀ y g, P y = {g} → I.Needed P g → P' y ≠ P y → ∃ m, P' m = {g} ∧ (I.LowT P g → I.Low P m ∧ I.a m = g))
    (hc : ∀ x, P' x ≠ P x → 3 ≤ (P' x).card → ∃ o, (I.InS P o ∨ ∃ u, I.InU P u ∧ o = I.cend P u) ∧ I.Claim P o x (P' x) ∧
      P' o ≠ P o ∧ (I.InQ0 P o → P' o = I.E P o))
    (hv : ∀ y, I.Zt P y → P' y = {I.b y} → ∃ g ∈ I.K y, g ∈ J P ∨ ∃ i, g ∈ P i ∧ (P i).card ≤ 2) : I.Exch P P' := by
  have loose : ∀ g, (∀ m, P' m ≠ {g}) → (∀ y, g ∈ P y → I.Frozen P y → P' y ≠ P y) → I.Loose P g := by
    intro g h1 h2
    by_contra hl
    unfold Loose at hl; push Not at hl
    have : ∃ x, g ∈ P x := by by_contra h; push Not at h; exact hl.1 ((mem_J P g).2 h)
    obtain ⟨x, hx⟩ := this
    have hfr : I.Frozen P x := by by_contra h; exact hl.2 x h hx
    have hne := h2 x hx hfr
    obtain ⟨g', hg', hn⟩ := hfr
    rw [hg', mem_singleton] at hx; subst hx
    obtain ⟨m, hm, _⟩ := hf x g hg' hn hne
    exact h1 m hm
  refine ⟨hst, fun y => ?_, fun g hg => ?_, fun y hy h2 g hg => ?_, hc, fun z hz hL hne => ?_, hv⟩
  · by_cases h : P' y = P y
    · exact .same h
    · exact hk y h
  · exact loose g (fun m hm => (mem_J P' g).1 hg m (by rw [hm]; exact mem_singleton_self g)) fun y hy _ e => (mem_J P' g).1 hg y (e ▸ hy)
  · refine loose g (fun m hm => ?_) fun x hx _ e => ?_
    · have := I.unique_holder P' hst hg (y := m) (by rw [hm]; exact mem_singleton_self g)
      rw [this, hm] at h2; simp at h2
    · have := I.unique_holder P' hst hg (y := x) (e ▸ hx)
      exact hy (this ▸ e)
  · obtain ⟨u, hu, ha⟩ := hL
    obtain ⟨m, hm, h⟩ := hf z _ hz.2 ⟨u, ha ▸ I.need_a u _ hu.2⟩ hne
    have := h ⟨u, hu, ha⟩
    exact ⟨m, this.1, this.2, hm⟩

/-- an exchange in which nobody falls, no member of H takes only its top, and somebody rises, is impossible at a maximal state -/
theorem no_exch (P P' : State A G) (hP : I.Max2 P) (h : I.Exch P P') (hz : ∀ y, I.Zt P y → P' y ≠ {I.b y}) (hf : ∀ y, ¬ I.Falls P P' y)
    (h3 : ∀ y, I.InH P y → P' y ≠ {I.a y}) (m : A) (hm : I.phi m (P m) < I.phi m (P' m)) : False := by
  have hTT := I.lemma5_6 P P' hP h fun _ y _ _ hz' e => absurd e (hz y hz')
  refine hP.max P' hTT ?_
  have h1 := I.Phi_le P P' hP.toTT h
  have h2 := I.Sig_lt P P' hP.toTT h h3 m hm (Or.inl fun y hy => absurd hy (hf y))
  rcases h1.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, h2⟩

end Core
end EFX.K4
