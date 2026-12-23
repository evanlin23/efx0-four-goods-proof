import Lean4k.S5.Kinds
import Lean4k.S4.L4_3
/-! # Lemma 5.6: validity -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- **Lemma 5.6**, validity -/
theorem lemma5_6v (P P' : State A G) (hP : I.Max2 P) (h : I.Exch P P')
    (hv : ∀ x y, P' x ≠ P x → 3 ≤ (P' x).card → I.Zt P y → P' y = {I.b y} → ¬ I.K y ⊂ P' x) : I.Valid P' := by
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  have uh' := fun {g : G} {x y : A} (h1 : g ∈ P' x) (h' : g ∈ P' y) => I.unique_holder P' h.st h1 h'
  have kc := fun y => I.kind_cases P P' hP.toTT y (h.kind y)
  -- needs of P' are needs of P, or the top of an agent that has fallen, which is a base of one good
  have need : ∀ g y, I.IsEdge y (P' y) {g} → I.Needed P g ∨ ∃ m, P' m = {g} := by
    intro g y hE
    rcases (kc y).2 with ⟨hle, _⟩ | ⟨_, _, e⟩ | ⟨⟨hz, e⟩, _, m, _, _, hm⟩
    · exact Or.inl ⟨y, I.P3need y _ _ (hP.adm y) (kc y).1 hle g hE⟩
    · rw [e] at hE; exact absurd hE (I.no_need_a y g)
    · have : ({g} : Finset G) = {I.a y} := by
        rcases e with e | e <;> rw [e] at hE
        · rcases (I.edge_b y hz.1.1 _).1 hE with h' | h'
          · exact h'
          · exact absurd h'.1.symm (I.K_ne_single y hz.1.1 g)
        · exact (I.edge_lazy y hz.1 _).1 hE
      exact Or.inr ⟨m, by rw [hm, this]⟩
  have v2 : ∀ i, 2 ≤ (P' i).card → ∀ g ∈ P' i, ¬ I.Needed P' g := by
    rintro i hc g hg ⟨y, hE⟩
    rcases need g y hE with hn | ⟨m, hm⟩
    · by_cases e : P' i = P i
      · rw [e] at hc hg; exact hP.valid.v2 i hc g hg hn
      · exact I.loose_not_needed P hP.valid g (h.src2 i e hc g hg) hn
    · have : i = m := uh' hg (by rw [hm]; exact mem_singleton_self g)
      rw [this, hm] at hc; simp at hc
  refine ⟨h.st, ?_, v2, ?_⟩
  · rintro g hg ⟨y, hE⟩
    rcases need g y hE with hn | ⟨m, hm⟩
    · exact I.loose_not_needed P hP.valid g (h.srcJ g hg) hn
    · exact (mem_J P' g).1 hg m (by rw [hm]; exact mem_singleton_self g)
  intro i y T' hiy hE hss
  -- edges with one good are done
  have h1 := card_lt_card hss
  have h0 := card_pos.2 (I.edge_nonempty y _ T' hE)
  have h2 : 2 ≤ T'.card := by
    by_contra hc
    obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T'.card = 1)
    exact v2 i (by omega) g (hss.1 (mem_singleton_self g)) ⟨y, hE⟩
  have h3 : 3 ≤ (P' i).card := by omega
  -- agents that have fallen have only the edge K_y
  have fallen : I.Falls P P' y → P' y = {I.b y} ∧ T' = I.K y := by
    rintro ⟨hz, e | e⟩ <;> rw [e] at hE
    · rcases (I.edge_b y hz.1.1 _).1 hE with h' | h'
      · rw [h'] at h2; simp at h2
      · exact ⟨e, h'.1⟩
    · rw [(I.edge_lazy y hz.1 _).1 hE] at h2; simp at h2
  by_cases hi : P' i = P i
  · -- an old base
    rw [hi] at hss h3
    have hd : Disjoint T' (P y) := disjoint_of_subset_left hss.1 (hP.valid.disj i y hiy)
    rcases (kc y).2 with ⟨hle, _⟩ | ⟨hH, hL, e⟩ | ⟨hf, _⟩
    · obtain ⟨T'', hT'', hE''⟩ := I.P3edge y _ _ (hP.adm y) (kc y).1 hle T' hE hd
      exact hP.valid.v3 i y T'' hiy hE'' (lt_of_le_of_lt hT'' hss)
    · rw [e] at hE; exact I.top_meets P hP.valid.toIsState y (I.inH_Q P y hH) hL T' hE h2 hd
    · obtain ⟨e, hK⟩ := fallen hf
      obtain ⟨g, hg, hg'⟩ := h.kv y hf.1 e
      have hgi : g ∈ P i := hss.1 (hK ▸ hg)
      rcases hg' with hJ | ⟨i', hi', hc'⟩
      · exact (mem_J P g).1 hJ i hgi
      · rw [uh hi' hgi] at hc'; omega
  · -- a claim that is handed out
    obtain ⟨o, ho, hcl, hoP, hoQ⟩ := h.clm i hi h3
    have hoH : ¬ I.InH P o := by
      intro hH
      rcases ho with ho | ⟨u, hu, rfl⟩
      · exact I.inS_not_Q P o ho (I.inH_Q P o hH)
      · rcases I.cend_eq_or P hP u with e | e
        · rw [e] at hH; exact I.inU_not_Q P u hu (I.inH_Q P u hH)
        · exact e.2 hH
    have hoT : ∀ {g : G}, g ∈ T' → g ∈ P y → y = o := fun {g} hg hgy => by
      rcases mem_union.1 (hcl.2.2.1 (hss.1 hg)) with h' | h'
      · exact uh hgy h'
      · exact absurd hgy ((mem_J P g).1 h' y)
    -- a new edge of y that is disjoint from its old base gives an edge of o inside J
    rcases (kc y).2 with ⟨hle, _⟩ | ⟨hH, hL, e⟩ | ⟨hf, _⟩
    · have hsoft : ∀ {T : Finset G}, T ⊂ P' i → T ⊆ J P → I.Hard P o T → ¬ I.Soft P o → False := by
        intro T hT hTJ hh hns
        obtain ⟨j, hj, hK⟩ := I.lemma4_3 P hP o T hh hTJ
        refine hcl.2.2.2 j (I.K j) (fun e => hns (e ▸ hj)) ?_ (hK.trans hT)
        rw [hj.2.2]; exact (I.edge_b j hj.1.1 _).2 (Or.inr ⟨rfl, Or.inl hj.1⟩)
      by_cases hU : I.InU P o
      · -- o ∈ U has a new base, which is {a_o} or K_o
        by_cases hyo : y = o
        · subst hyo
          have hm := (I.inU_facts P y hU).1
          rcases h.kind y with e | e | ⟨k, hq, _⟩ | ⟨hH, _⟩ | ⟨hs, e⟩ | ⟨m, hz, _⟩ | ⟨m, hz, _⟩ | ⟨_, hH, _⟩
          · exact hoP e
          · have e' := ((I.inU_facts P y hU).2.2.2.2 _).1 e
            rw [e'] at hE
            have hb := I.edge_mild_a y T' hm hE h2
            -- T' is a better base inside P_y ∪ J
            have ha := I.edge_adm y _ _ (Or.inr (Or.inl ⟨_, I.aR y, rfl⟩)) hE
            have hphi : I.phi y (P y) < I.phi y T' := by
              have h5 := I.P2 y _ _ (Or.inr (Or.inl ⟨_, I.aR y, rfl⟩)) hE fun hk => by
                have := singleton_injective hk.2.1; exact I.ne_ab y this
              have := (I.phi_mild y hm).1; have := (I.inU_facts P y hU).2.2.2.1; omega
            obtain ⟨z, T'', hz, hE'', hss''⟩ := I.lemma4_1 P hP y (I.inU_facts P y hU).2.1 T' (hss.1.trans hcl.2.2.1) ha hphi
            exact hcl.2.2.2 z T'' hz hE'' (hss''.trans hss)
          · exact I.inU_not_Q P y hU hq.1
          · exact hoH hH
          · rw [e, (I.edge_lazy y hm _)] at hE; rw [hE] at h2; simp at h2
          · exact (I.zt_facts' P y hz).1 hU
          · exact (I.zt_facts' P y hz).1 hU
          · exact hoH hH
        · have hd : Disjoint T' (P y) := disjoint_left.2 fun g hg hgy => hyo (hoT hg hgy)
          obtain ⟨T'', hT'', hE''⟩ := I.P3edge y _ _ (hP.adm y) (kc y).1 hle T' hE hd
          exact hcl.2.2.2 y T'' hyo hE'' (lt_of_le_of_lt hT'' hss)
      · have hns : ¬ I.Soft P o := fun hs => hU (Or.inl hs)
        by_cases hd : Disjoint T' (P y)
        · obtain ⟨T'', hT'', hE''⟩ := I.P3edge y _ _ (hP.adm y) (kc y).1 hle T' hE hd
          have hss'' : T'' ⊂ P' i := lt_of_le_of_lt hT'' hss
          by_cases hyo : y = o
          · subst hyo
            refine hsoft hss'' (fun g hg => ?_) ⟨hE'', fun h => hns h.1⟩ hns
            exact (mem_union.1 (hcl.2.2.1 (hss''.1 hg))).resolve_left fun h' => disjoint_left.1 (I.edge_disj y hE'') hg h'
          · exact hcl.2.2.2 y T'' hyo hE'' hss''
        · obtain ⟨g, hg, hgy⟩ := not_disjoint_iff.1 hd
          have hyo := hoT hg hgy
          subst hyo
          have hQ0 : ¬ I.InQ0 P y := fun hq => by
            have hs := (I.tab_facts y _ hq.1).2.2.2.2.2.1
            rw [hoQ hq] at hE; exact I.no_edge_safe y _ T' hs hE
          rcases h.kind y with e | e | ⟨k, hq, _⟩ | ⟨hH, _⟩ | ⟨hs, e⟩ | ⟨m, hz, e, _⟩ | ⟨m, hz, e, _⟩ | ⟨_, hH, _⟩
          · exact hoP e
          · have hfree : I.Free P y := by
              rcases ho with ho | ⟨u, hu, e⟩
              · exact ho.1
              · rw [e]; exact (I.cend_card P hP u hu).1
            have hk : ¬ I.KEdge y (P y) (P' y) := fun hk => e.2 ⟨⟨hk.1, hfree, hk.2.1⟩, hk.2.2⟩
            have p1 := I.P2 y _ _ (hP.adm y) e.1 hk
            have p2 : I.phi y (P' y) ≤ I.phi y T' := by
              by_cases hk' : I.KEdge y (P' y) T'
              · exact (I.P2K y _ _ hk').ge
              · exact (I.P2 y _ _ (kc y).1 hE hk').le
            obtain ⟨z, T'', hz, hE'', hss''⟩ := I.lemma4_1 P hP y hfree T' (hss.1.trans hcl.2.2.1)
              (I.edge_adm y _ _ (kc y).1 hE) (by omega)
            exact hcl.2.2.2 z T'' hz hE'' (hss''.trans hss)
          · exact hQ0 hq
          · exact hoH hH
          · exact hns hs
          · have := I.phi_mild y hz.1; rw [e, this.2.1, hz.2, this.1] at hle; omega
          · have := I.phi_mild y hz.1; rw [e, this.2.2, hz.2, this.1] at hle; omega
          · exact hoH hH
    · rw [e] at hE
      refine I.top_meets P hP.valid.toIsState y (I.inH_Q P y hH) hL T' hE h2 (disjoint_left.2 fun g hg hgy => ?_)
      exact hoH (hoT hg hgy ▸ hH)
    · obtain ⟨e, hK⟩ := fallen hf
      exact hv i y hi h3 hf.1 e (hK ▸ hss)

/-- **Lemma 5.6**, with 3.1: an exchange gives a state of TT*, unless a claim with three goods that is handed out strictly contains
`K_y` for an agent `y` of kind (v) -/
theorem lemma5_6 (P P' : State A G) (hP : I.Max2 P) (h : I.Exch P P')
    (hv : ∀ x y, P' x ≠ P x → 3 ≤ (P' x).card → I.Zt P y → P' y = {I.b y} → ¬ I.K y ⊂ P' x) : I.TT P' := by
  have kc := fun y => I.kind_cases P P' hP.toTT y (h.kind y)
  refine I.lemma3_1 P P' hP.toTT (I.lemma5_6v P P' hP h hv) (fun i => (kc i).1) (fun t ht => ?_) (fun i hi hn => ?_)
  · obtain ⟨z, hz, ha, _⟩ := I.zt_facts P hP.toTT t ht
    by_cases e : P' z = P z
    · exact ⟨z, by rw [e, hz.2, ha], ha, Or.inl hz⟩
    · obtain ⟨m, h1, h2, h3⟩ := h.rs z hz (by rw [ha]; exact ht) e
      rw [ha] at h2 h3
      exact ⟨m, h3, h2, Or.inr h1⟩
  · rcases (kc i).2 with ⟨hle, _⟩ | ⟨_, _, e⟩ | ⟨hf, _, m, h1, h2, _⟩
    · exfalso
      have h1 := (I.phi_low i hi.1 _ (kc i).1).1.1 hi.2
      exact hn ((I.low_iff P hP.toTT i hi.1).2 (by omega))
    · exact absurd hi.2 (I.low_a i _ e)
    · exact ⟨hf.1, m, h1, h2⟩

end Core
end EFX.K4
