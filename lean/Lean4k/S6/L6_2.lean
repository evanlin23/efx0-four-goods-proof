import Lean4k.S6.Improve
/-! # Lemma 6.2: U is not empty -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem Ctx.nonempty_base [Nonempty A] {I : Core A G} {P : State A G} {C : A → Option A} (h : I.Ctx P C) :
    (∃ i, I.Live P i) ∧ ∀ i, I.Live P i → I.Free P i → P i ≠ ∅ := I.lemma4_9 P (h.toOptimal.max2 I) (h.ns P h.tt)

/-- **Lemma 6.2** -/
theorem lemma6_2 [Nonempty A] (P : State A G) (C : A → Option A) (h : I.Ctx P C) (F : I.Frame P C) : ∃ u, I.InU P u := by
  classical
  by_contra hno
  have hP := (h.toOptimal.max2 I)
  obtain ⟨⟨i₀, hi₀⟩, h0⟩ := h.nonempty_base
  have hD : ∀ x, ¬ I.Dom P x := fun x hx => by
    obtain ⟨_, n, _, hn⟩ := I.lemma5_7 P hP h0 C h.csys F x hx
    exact hno ⟨n, hn⟩
  have hQ : ∀ x, I.Live P x → I.InQ0 P x := fun x hx => by
    rcases I.live_cases P hP.toTT h0 x hx with h | h | h | h
    · exact absurd (Or.inl h) (hD x)
    · exact absurd (Or.inr (Or.inl h)) (hD x)
    · exact ⟨h, fun h' => hD x (Or.inr (Or.inr h'))⟩
    · exact absurd ⟨x, h⟩ hno
  obtain ⟨y, hy, hmin⟩ := (I.chain_wf P hP).has_min {x | I.InQ0 P x} ⟨i₀, hQ i₀ hi₀⟩
  have hyf := (I.lemma4_4a P hP y hy.1).1
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  let X : G → A := fun g => if h : ∃ i, g ∈ P i then h.choose else y
  have X1 : ∀ i, ∀ g ∈ P i, X g = i := fun i g hg => by
    have h : ∃ i, g ∈ P i := ⟨i, hg⟩
    simp only [X, dif_pos h]; exact uh h.choose_spec hg
  have X2 : ∀ g ∈ J P, X g = y := fun g hg => by
    have h : ¬ ∃ i, g ∈ P i := fun ⟨i, hi⟩ => (mem_J P g).1 hg i hi
    simp only [X, dif_neg h]
  have inP : ∀ g i, X g = i → g ∈ P i ∨ (g ∈ J P ∧ i = y) := fun g i hg => by
    by_cases h : ∃ i, g ∈ P i
    · obtain ⟨k, hk⟩ := h; rw [X1 k g hk] at hg; exact Or.inl (hg ▸ hk)
    · push Not at h; have hJ := (mem_J P g).2 h; exact Or.inr ⟨hJ, hg.symm.trans (X2 g hJ)⟩
  refine h.ns P h.tt ⟨X, X1, fun g hg => by rw [X2 g hg]; exact hyf, fun i j T hij hE hss => ?_⟩
  have mT : ∀ g ∈ T, g ∈ P i ∨ (g ∈ J P ∧ i = y) := fun g hg => inP g i (by have := hss.1 hg; simpa using this)
  by_cases hi : i = y
  · subst hi
    have hj := hQ j fun hs => I.no_edge_safe j _ T hs hE
    have := I.lemma4_5a P hP j i hj (Or.inr (Or.inl hy.1)) hij.symm (by
      rw [show I.E P j = T from ((I.tab_edge _ _ _ hj.1).1 hE).symm]
      exact fun g hg => mem_union.2 ((mT g hg).imp id fun h => h.1))
    exact hmin j hj (Relation.TransGen.single this)
  · refine hP.valid.v3 i j T hij hE (lt_of_lt_of_le hss fun g hg => ?_)
    exact (inP g i (by simpa using hg)).resolve_right fun h => hi h.2

end Core
end EFX.K4
