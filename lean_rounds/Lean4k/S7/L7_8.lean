import Lean4k.S7.Stay
/-! # Lemma 7.8: commits stay -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- **Lemma 7.8.** Hypothesis (a) is `h` together with `hiii`. (b) is `hb` and `hp`; `hp` is Fix D2: if a member of Q⁰ moves, then some member of Q⁰ that
moves (the first one on its chain or path) gets its complete edge or is not locked. (c) is `hc1`, `hc2`; (d) is `hd`, `hd'`. -/
theorem lemma7_8 (P P' : State A G) (C : A → Option A) (hP : I.Max2 P) (hP' : I.TT P') (hC : I.CSys P C)
    (hSig : I.Sig P = I.Sig P') (h : I.Exch P P')
    (hiii : ∀ y, I.InH P y → P' y ≠ {I.a y})
    (hiiH : ∀ y k, I.InH P y → k ∈ P y → P' y ≠ {I.tq P y, k})
    (hp : ∀ y, I.InQ0 P y → P' y ≠ P y → ∃ c, I.InQ0 P c ∧ P' c ≠ P c ∧ (P' c = I.E P c ∨ ¬ I.Locked c))
    (hb : ∀ y g, I.Frozen P y → ¬ I.ZU P y → P' y ≠ P y → g ∈ P y → ∃ m, P' m = {g} ∧ I.IsEdge m (P m) {g})
    (hc1 : ∀ f, I.Falls P P' f → I.UT P (I.a f) ∧ ∀ g ∈ P' f, g ∈ J P ∨ ∃ j, I.Free P j ∧ g ∈ P j ∧ P' j ≠ P j)
    (hc2 : ∀ f, I.Zt P f → P' f = {I.b f} → ∃ g ∈ I.K f, g ∈ I.GJ P C ∨ (∃ u, I.InU P u ∧ C u = none ∧ g ∈ I.zone P u) ∨
      ∃ r, I.InS P r ∧ g ∈ I.zone P r)
    (hd : ∀ u, (C u).isSome → P' u = P u) (hd' : I.comGoods P C ⊆ J P') :
    (∀ q, (I.InQ P q ↔ I.InQ P' q) ∧ (I.InH P q ↔ I.InH P' q)) ∧ I.CSys P' C := by
  -- whoever rises gets the good of an agent that falls
  have star : ∀ m, I.phi m (P m) < I.phi m (P' m) → I.phi m (P' m) ≤ I.phi m (P m) + 1 ∧ ∃ y, I.Falls P P' y ∧ P' m = {I.a y} := by
    intro m hm
    constructor
    · by_contra hc
      have := I.Sig_lt P P' hP.toTT h hiii m hm (Or.inr (by omega)); omega
    · by_contra hc
      push Not at hc
      have := I.Sig_lt P P' hP.toTT h hiii m hm (Or.inl hc); omega
  -- a frozen mild agent at {b} does not move
  have nofb : ∀ m, P m = {I.b m} → P' m ≠ P m → ¬ I.Frozen P m := by
    intro m hbm hne hfr
    have hnz : ¬ I.ZU P m := fun hz => I.ne_ab m (singleton_injective (hz.1.2.symm.trans hbm))
    obtain ⟨m2, h1, h2⟩ := hb m (I.b m) hfr hnz hne (by rw [hbm]; exact mem_singleton_self _)
    have h3 := (Frame.phi_edge hP.toTT m2 _ h2).2 fun hk => I.K_ne_single m2 hk.1.1 _ hk.2.2.symm
    rw [← h1] at h3
    obtain ⟨y, hy, h4⟩ := (star m2 h3).2
    have h5 : I.b m = I.a y := singleton_injective (h1.symm.trans h4)
    have : y = m := I.unique_holder P hP.valid.toIsState (g := I.b m) (by rw [hy.1.2, h5]; exact mem_singleton_self _) (by rw [hbm]; exact mem_singleton_self _)
    subst this; exact I.ne_ab y h5.symm
  -- whoever rises is a member of U at its top
  have rise : ∀ m, I.phi m (P m) < I.phi m (P' m) → I.InU P m ∧ P' m = {I.a m} := by
    intro m hm
    obtain ⟨h1, y, hy, h2⟩ := star m hm
    obtain ⟨m', hl, _, ha, h3⟩ := I.balance P P' hP.toTT h y hy
    have : m = m' := I.unique_holder P' h.st (g := I.a y) (by rw [h2]; exact mem_singleton_self _) (by rw [h3]; exact mem_singleton_self _)
    subst this
    have hne : P' m ≠ P m := fun e => by rw [e] at hm; omega
    have h0 := (I.low_iff P hP.toTT m hl.1).1 hl
    have h4 := (I.phi_mild m hl.1).1
    rw [ha, ← h2] at h4
    refine ⟨?_, by rw [ha]; exact h2⟩
    rcases (I.phi_low m hl.1 _ (hP.adm m)).2.1 (by omega) with e | e
    · exact Or.inl ⟨hl.1, nofb m e hne, e⟩
    · exact Or.inr ⟨hl.1, e⟩
  have edgeQ : ∀ m, I.InQ P m → P' m = I.E P m → False := by
    intro m hq he
    have hE : I.IsEdge m (P m) (P' m) := (I.tab_edge _ _ _ hq).2 he
    refine I.inU_not_Q P m (rise m ((Frame.phi_edge hP.toTT m _ hE).2 fun hk => ?_)).1 hq
    have := I.inQ_card P m hq; rw [hk.2.1] at this; simp at this
  have noQ0 : ∀ y, I.InQ0 P y → P' y = P y := by
    intro y hy
    by_contra hne
    obtain ⟨c, hc, hcm, h1⟩ := hp y hy hne
    rcases h.kind c with e | e | ⟨k, _, hk, e⟩ | ⟨hH, _⟩ | ⟨hs, _⟩ | ⟨m, hz, _⟩ | ⟨m, hz, _⟩ | ⟨_, hH, _⟩
    · exact hcm e
    · exact edgeQ c hc.1 ((I.tab_edge _ _ _ hc.1).1 e.1)
    · rcases h1 with h1 | h1
      · exact edgeQ c hc.1 h1
      · have := (I.lemma4_4b c _ hc.1 k hk).2.2 h1
        exact I.inU_not_Q P c (rise c (by rw [e]; exact this)).1 hc.1
    · exact hc.2 hH
    · exact I.inU_not_Q P c (Or.inl hs) hc.1
    · exact (I.zt_facts' P c hz).2.1 hc.1
    · exact (I.zt_facts' P c hz).2.1 hc.1
    · exact hc.2 hH
  have hq : I.Quiet P P' C := by
    refine ⟨fun m hne => ?_, hd, hd', fun f hz hne => ?_, fun f hz hfb => hc2 f hz.1 hfb⟩
    · rcases h.kind m with e | e | ⟨k, hq0, _⟩ | ⟨hH, _, e⟩ | ⟨hs, e⟩ | ⟨m', hz, e, _⟩ | ⟨m', hz, e, _⟩ | ⟨k, hH, hk, e⟩
      · exact absurd e hne
      · by_cases hk : I.KEdge m (P m) (P' m)
        · exact absurd ⟨⟨hk.1, nofb m hk.2.1 hne, hk.2.1⟩, hk.2.2⟩ e.2
        · have := rise m ((Frame.phi_edge hP.toTT m _ e.1).2 hk)
          exact Or.inl ⟨this.1, Or.inl this.2⟩
      · exact absurd (noQ0 m hq0) hne
      · exact absurd e (hiii m hH)
      · exact Or.inl ⟨Or.inl hs, Or.inr (Or.inr e)⟩
      · exact Or.inr ⟨⟨hz, (hc1 m ⟨hz, Or.inl e⟩).1⟩, Or.inl e⟩
      · exact Or.inr ⟨⟨hz, (hc1 m ⟨hz, Or.inr e⟩).1⟩, Or.inr e⟩
      · exact absurd e (hiiH m k hH hk)
    · refine (hc1 f ⟨hz.1, ?_⟩).2
      have hzf := I.zt_facts' P f hz.1
      rcases h.kind f with e | e | ⟨k, hq0, _⟩ | ⟨hH, _, e⟩ | ⟨hs, e⟩ | ⟨m', _, e, _⟩ | ⟨m', _, e, _⟩ | ⟨_, hH, _⟩
      · exact absurd e hne
      · have := (rise f ((Frame.phi_edge hP.toTT f _ e.1).2 fun hk => I.ne_ab f (singleton_injective (hz.1.2.symm.trans hk.2.1)))).1
        exact absurd this hzf.1
      · exact absurd hq0.1 hzf.2.1
      · exact absurd (I.inH_InQ P f hH) hzf.2.1
      · exact absurd (Or.inl hs) hzf.1
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd (I.inH_InQ P f hH) hzf.2.1
  exact ⟨fun q => ⟨hq.Q I hP q, hq.H I hP q⟩, (hq.csys I hP hP' hC).1⟩

end Core
end EFX.K4
