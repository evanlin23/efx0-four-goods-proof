import Lean4k.Path.Walks
/-! # Path: claims on the main agent do not contain the edges `K_f` of released exits -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

section
variable {I} {P : State A G} {C : A → Option A} {s : A → A} {σ : A → Option (Arc A G)} {R : Finset A}

/-- what an active agent gives lies in its zone together with the goods of `J` that it uses -/
theorem Load.gB_sub (L : I.Load P σ R) (hP : I.Maximal P) (y : A) (h : I.Act P σ y) : I.gB P σ R y ⊆ I.zone P y ∪ gD σ R y := by
  obtain ⟨f, hf, _⟩ := (L.gift (s := id) y h).give hP
  exact hf.wsub

/-- **claims on the main agent**: let `v` be lazy and not loaded, and let every released agent reach `v`. An arc of `v` with its cost in the pile does not
contain `K_f` strictly if `f` is the exit of a released agent. Otherwise `v` gives `K_f` to `f`, and the arc of `v` becomes a commit of `f`. -/
theorem Load.claims (L : I.Load P σ R) (ac : I.Acyc P s σ) (com : I.Coms P C σ R) (hO : I.Optimal P C) (hs : I.Succ P s)
    (v : A) (hv : I.Lazy P v) (h0 : σ v = none) (hR : ∀ l ∈ R, I.Reach P s σ l v) (α : Arc A G) (ha : I.IsArc P v α)
    (hDc : ∀ m β, m ∉ R → σ m = some β → Disjoint α.D β.D) (l : A) (β : Arc A G) (hl : l ∈ R) (e : σ l = some β) : ¬ I.K β.x ⊂ α.T := by
  classical
  intro hK
  have hP := hO.maximal
  have hh := I.inU_host P v (Or.inr hv)
  have hsub := I.arc_sub P hP v hh α ha
  -- the last such agent
  obtain ⟨l, ⟨hl, β, e, hK⟩, hlast⟩ := ac.wf.has_min {l | l ∈ R ∧ ∃ β, σ l = some β ∧ I.K β.x ⊂ α.T} ⟨l, hl, β, e, hK⟩
  have hlast : ∀ l' β', l' ∈ R → σ l' = some β' → I.Reach P s σ β.x l' → ¬ I.K β'.x ⊂ α.T := fun l' β' h1 h2 h3 h4 =>
    hlast l' ⟨h1, β', h2, h4⟩ (Relation.TransGen.head' (.load l β e) h3)
  obtain ⟨_, e', hz, -⟩ := L.rel l hl
  rw [e] at e'; cases e'
  have hKc := I.K_card _ hz.1.1.1
  have h3 : 3 ≤ α.T.card := by have := card_lt_card hK; omega
  obtain ⟨hc, hD⟩ : I.RootArc P v α.x α.T α.D := by
    refine ha.2.2.resolve_right fun ⟨g, hg, q, hq, _, hT, _⟩ => ?_
    have hq := (Relation.TransGen.tail'_iff.1 hq).choose_spec.2.1
    rcases hT with h | ⟨k, _, h⟩
    · have := I.inQ_card P q hq; rw [h] at h3; omega
    · have := card_le_two (a := k) (b := g); rw [h] at h3; omega
  obtain ⟨_, hxa, hT3⟩ := I.edge_three _ _ _ (hP.adm _) hc.2.1 h3
  have hna : ¬ I.Act P σ v := fun h => h.elim (fun h => h h0) hh.1
  have hfv : I.Reach P s σ β.x v := by
    rcases Relation.ReflTransGen.cases_head (hR l hl) with h | ⟨c, h1, h2⟩
    · rw [h, h0] at e; cases e
    · rw [L.unique l β.x c (.load l β e) h1]; exact h2
  have hdD : ∀ S ⊆ α.D, ∀ y, Disjoint S (gD σ R y) := fun S hS y => by
    unfold gD
    cases e' : σ y with
    | none => exact disjoint_empty_right _
    | some γ =>
      dsimp only
      split_ifs with h
      exacts [disjoint_empty_right _, disjoint_of_subset_left hS (hDc y γ h e')]
  by_cases hxf : α.x = β.x
  · -- the exit of the arc is `f` itself: a cycle
    have ht := I.arc_two P hP v hh α ha
    have r := L.close ac hP hs v β.x α.T α.D hna hfv (.full (Or.inr (Or.inr hv)) (hxf ▸ ha)) ht.2 (fun y _ => hdD _ subset_rfl y) fun l' β' h1 h2 h3 => hlast l' β' h1 h2 h3
    refine r.no_hard hP hs v (mem_insert_self ..) ?_ (by rw [Function.update_self]; exact ht.2)
    simp only [Function.update_self]
    exact ⟨hxf ▸ ht.1, fun h => h.1.2.1 hz.frozen⟩
  have hKJ : I.K β.x ∩ J P ⊆ α.D := by rw [hD]; exact inter_subset_inter_right hK.1
  have r := L.close ac hP hs v β.x (I.K β.x) (I.K β.x ∩ J P) hna hfv (.sub α.x α.T (Or.inr (Or.inr hv)) hc hz hK rfl rfl) hKc.ge (fun y _ => hdD _ hKJ y) fun l' β' h1 h2 _ h4 => by
    have := card_lt_card h4
    obtain ⟨_, e', hz', _⟩ := L.rel l' h1
    rw [h2] at e'; cases e'
    rw [hKc, I.K_card _ hz'.1.1.1] at this; omega
  obtain ⟨P', hX, h1, _, hmv, hg, hce⟩ := r.main hP hs
  have hwv : ∀ y ∈ I.walk P s σ β.x, y ≠ v := fun y hy h => hna (h ▸ ((I.mem_walk ..).1 hy).2)
  have hf' : P' β.x = I.K β.x := by have := h1 v (mem_insert_self ..); simpa only [Function.update_self] using this
  have hcv : I.cend P v = v := hce v (mem_insert_self ..) (by rw [Function.update_self]; exact hz) (by simp only [Function.update_self])
  rw [hcv] at hc
  have hR' := hX.regular hP.toRegular
  have st' := hR'.valid.toIsState
  have hS : I.Sig P = I.Sig P' := le_antisymm (hX.sig_le hP.toRegular) (hP.max P' hR')
  -- every other mover gets its goods from an agent on the walk
  have src : ∀ i, P' i ≠ P i → i = β.x ∨ ∃ y ∈ I.walk P s σ β.x, nx s σ y = i ∧ P' i = I.gB P σ R y := by
    intro i hi
    rcases hmv i hi with ⟨y, hy, e'⟩ | h
    · have h2 := h1 y hy
      rcases mem_insert.1 hy with rfl | hy
      · left; rw [Function.update_self] at e'; exact e'.symm
      · right
        rw [Function.update_of_ne (hwv y hy)] at e'
        simp only [Function.update_of_ne (hwv y hy)] at h2
        exact ⟨y, hy, e', by rw [← e']; exact h2⟩
    · cases h
  have hTs : α.T ⊆ P v ∪ J P := hc.2.2.1
  have hTz : α.T ⊆ I.zone P v ∪ α.D := hsub.1
  have far : ∀ i, P' i ≠ P i → i ≠ β.x → Disjoint (P' i) α.T := by
    intro i hi hne
    obtain ⟨y, hy, _, h2⟩ := (src i hi).resolve_left hne
    have hyA := ((I.mem_walk ..).1 hy).2
    have hyr : ∀ p, ¬ I.Child P p y := (L.gift (s := s) y hyA).root
    rw [h2]
    refine disjoint_of_subset_left (L.gB_sub hP y hyA) (disjoint_of_subset_right hTz ?_)
    have hgJ : gD σ R y ⊆ J P := by
      obtain ⟨_, hf, _⟩ := (L.gift (s := s) y hyA).give hP; exact hf.dJ
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨I.zone_disj P hP y v hyr (I.not_child P v (Or.inr (Or.inr hv))) (hwv y hy), disjoint_of_subset_right hsub.2 (I.zone_disj_J P y)⟩,
      (disjoint_of_subset_right hgJ (I.zone_disj_J P v)).symm, (hdD _ subset_rfl y).symm⟩
  have hvm : P' v ≠ P v := (hg v (r.back v (mem_insert_self ..)).symm).1
  have hsub' : α.T ⊆ P' β.x ∪ J P' := fun g hgT => by
    by_cases h : g ∈ P' β.x
    · exact mem_union_left _ h
    refine mem_union_right _ ((mem_J P' g).2 fun i hi => ?_)
    by_cases h2 : P' i = P i
    · rcases mem_union.1 (hTs hgT) with h3 | h3
      · have := I.unique_holder P hP.valid.toIsState (h2 ▸ hi) h3; exact hvm (this ▸ h2)
      · exact (mem_J P g).1 h3 i (h2 ▸ hi)
    · exact disjoint_left.1 (far i h2 fun h' => h (h' ▸ hi)) hi hgT
  have hffree : I.Free P' β.x := I.free_of_card P' _ (by rw [hf']; exact hKc.ge)
  have cheap : ∀ f, I.ZU P f → P' f = {I.b f} → ∃ y ∈ R, ∃ γ, σ y = some γ ∧ γ.x = f ∧ I.Reach P s σ β.x y := by
    intro f hzf hb
    have hm : P' f ≠ P f := fun h => I.ne_ab f (singleton_injective (hzf.1.2.symm.trans (h.symm.trans hb)))
    rcases src f hm with rfl | ⟨y, hy, h2, h3⟩
    · exact absurd (hf'.symm.trans hb) (I.K_ne_single _ hz.1.1.1 _)
    · subst h2
      have hy := (I.mem_walk ..).1 hy
      obtain ⟨h4, γ, h5, h6⟩ := L.cheap_iff hP hs y hy.2 hzf.1 (h3.symm.trans hb)
      exact ⟨y, h4, γ, h5, h6, hy.1⟩
  -- the minimality of the claim in the new state
  have key : ∀ y T', y ≠ β.x → I.IsEdge y (P' y) T' → ¬ T' ⊂ α.T := by
    intro y T' hy hE hT
    by_cases h2 : P' y = P y
    · exact hc.2.2.2 y T' (fun h => hvm (h ▸ h2)) (h2 ▸ hE) hT
    have hT2 := I.two_goods P' hR'.valid _ hffree y T' hE (hT.1.trans hsub')
    have single : I.Mild y → P' y = I.K y → False := fun hm h => by rw [h, I.edge_lazy y hm] at hE; rw [hE] at hT2; simp at hT2
    have hm := hg y (hmv y h2)
    rcases hm.2 with ⟨hU, h | h⟩ | ⟨hzy, h | h⟩
    · have hmy := (I.inU_facts P y hU).1
      have hph := I.phi_mild y hmy
      rw [h] at hE
      by_cases hyv : y = v
      · subst hyv
        have h4 := I.own_improvement P hP y hh.1 T' (I.edge_adm y _ _ (I.adm_a y) hE) (by have := card_lt_card hT; have := I.edge_card _ _ _ (hP.adm _) hc.2.1; omega)
          (hT.1.trans hTs)
        have h5 := I.P2 y _ _ (I.adm_a y) hE fun h => I.ne_ab y (singleton_injective h.2.1)
        rw [hv.2, hph.2.2] at h4; omega
      · obtain ⟨h4, k, hk⟩ := I.edge_mild_a y T' hmy hE hT2
        have hk := mem_inter.1 hk
        have meet : ∀ g ∈ T', g ∉ P y := fun g hg' hgy => by
          rcases mem_union.1 (hTs (hT.1 hg')) with h' | h'
          · exact hyv (I.unique_holder P hP.valid.toIsState hgy h')
          · exact (mem_J P g).1 h' y hgy
        rcases hU with hU | hU
        · exact meet _ h4 (by rw [hU.2.2]; exact mem_singleton_self _)
        · exact meet k hk.1 (by rw [hU.2]; exact hk.2)
    · exact single (I.inU_facts P y hU).1 h
    · rw [h] at hE
      rcases (I.edge_b y hzy.1.1.1 _).1 hE with h' | h'
      · rw [h'] at hT2; simp at hT2
      · obtain ⟨y', h4, γ, h5, h6, h7⟩ := cheap y hzy h
        exact hlast y' γ h4 h5 h7 (by rw [h6, ← h'.1]; exact hT)
    · exact single hzy.1.1 h
  have hTJ : ∀ u x, C u = some x → Disjoint (I.cst P u x) α.T := fun u x hu => by
    have h2 := (I.commit_facts P hP.toRegular u x (hO.csys.com u x hu)).2.2.1
    have h3 := hDc u _ (com u x hu).2 (com u x hu).1
    refine disjoint_left.2 fun g hg hgT => disjoint_left.1 h3 ?_ hg
    rw [hD]; exact mem_inter.2 ⟨hgT, h2 hg⟩
  -- the old commits stay
  have hcs := I.commits_stay P P' C hP hR' hO.csys (fun m hm => (hg m (hmv m hm)).2) fun u x hu => by
    obtain ⟨eu, hu'⟩ := com u x hu
    have hcm := hO.csys.com u x hu
    have hcf := I.commit_facts P hP.toRegular u x hcm
    have hnw : u ∉ I.walk P s σ β.x := fun hw => by
      have e1 : nx s σ u = x := by simp [nx, eu]
      have e2 : I.gB P σ R u = I.T3 x := by simp [gB, eu, hu']
      refine r.no_hard hP hs u (mem_insert_of_mem hw) ?_ ?_ <;> simp only [Function.update_of_ne (hwv u hw), e1, e2]
      · exact ⟨hcm.2.1.2.1, fun h => I.ne_ab x (singleton_injective (hcf.1.symm.trans h.1.2.2))⟩
      · rw [hcf.2.1]; omega
    refine ⟨?_, fun g hgc => (mem_J P' g).2 fun i hi => ?_, fun f hzf hb hKf => ?_⟩
    · by_contra hne
      rcases src u hne with h | ⟨y, hy, h2, _⟩
      · rw [h] at hcm; exact (I.inU_facts P _ (Or.inr hcm.1)).2.1 hz.frozen
      · exact hnw ((I.mem_walk ..).2 ⟨h2 ▸ L.walk_next _ y hy, Or.inl (by rw [eu]; simp)⟩)
    · have hgJ := hcf.2.2.1 hgc
      by_cases h2 : P' i = P i
      · exact (mem_J P g).1 hgJ i (h2 ▸ hi)
      rcases src i h2 with rfl | ⟨y, hy, _, h3⟩
      · rw [hf'] at hi; exact disjoint_left.1 (hTJ u x hu) hgc (hK.1 hi)
      · have hyA := ((I.mem_walk ..).1 hy).2
        rw [h3] at hi
        have hgD := (mem_union.1 (L.gB_sub hP y hyA hi)).resolve_left fun h => disjoint_left.1 (I.zone_disj_J P y) h hgJ
        have hd := L.costs y u fun h => hnw (h ▸ hy)
        exact disjoint_left.1 hd hgD (by simp only [gD, eu, if_neg hu']; exact hgc)
    · obtain ⟨y, h4, γ, h5, h6, _⟩ := cheap f hzf hb
      refine L.noK y u γ _ h4 hu' h5 eu (h6 ▸ hKf.ssubset_of_ne fun h => ?_)
      have := I.K_card f hzf.1.1.1; rw [h, hcf.2.1] at this; omega
  have hCf : C β.x = none := by
    by_contra h
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
    exact (I.inU_facts P _ (Or.inr (hO.csys.com _ x hx).1)).2.1 hz.frozen
  have hl' : I.Lazy P' β.x := ⟨hz.1.1, hf'⟩
  have hcf' : I.cend P' β.x = β.x := by
    rcases Relation.ReflTransGen.cases_head (chainEnd_cend st' (I.inU_host P' _ (Or.inr hl'))).1 with h | ⟨c, hc', _⟩
    · exact h.symm
    · obtain ⟨h2, h4⟩ := I.nextC_some P' _ c hc'
      refine absurd hK (key c _ (fun h => I.lazy_not_Q P' _ hl' (h ▸ h2)) ?_)
      rw [← hf', ← h4]; exact (I.tab_edge _ _ _ h2).2 rfl
  have hxs : P' α.x = P α.x := by
    by_contra hne
    have hfar := far _ hne hxf
    rcases (hg _ (hmv _ hne)).2 with ⟨hU, _⟩ | ⟨_, h | h⟩
    · rcases hU with h | h
      · exact I.ne_ab _ (singleton_injective (hxa.symm.trans h.2.2))
      · exact I.K_ne_single _ h.1.1 _ (h.2.symm.trans hxa)
    · exact disjoint_left.1 hfar (by rw [h]; exact mem_singleton_self _) (by rw [hT3]; simp [T3])
    · exact disjoint_left.1 hfar (show I.c α.x ∈ _ by rw [h]; simp [K]) (by rw [hT3]; simp [T3])
  refine I.one_more P P' C hO hR' hS hcs.1 β.x α.x hCf ⟨hl', ?_, by rw [hcf', hf', ← hT3]; exact hK⟩ fun u x hu => ?_
  · rw [hcf', ← hT3]; exact ⟨hxf, by rw [hxs]; exact hc.2.1, hsub', key⟩
  · rw [hcs.2 u x hu]; unfold cst; rw [hcf', ← hT3]; exact disjoint_of_subset_right sdiff_subset (hTJ u x hu)
end

end Core
end EFX.K4
