import Lean4k.Arcs.Run
/-! # Arcs: commits, and three improvements that keep Σ -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the facts about a commit -/
theorem commit_facts (P : State A G) (hP : I.Regular P) (u x : A) (h : I.IsCommit P u x) :
    P x = {I.a x} ∧ (I.T3 x).card = 3 ∧ I.cst P u x ⊆ J P ∧ I.cst P u x = I.T3 x ∩ J P ∧ I.T3 x = P (I.cend P u) ∪ I.cst P u x := by
  obtain ⟨hl, hc, hss⟩ := h
  have hu := I.inU_host P u (Or.inr hl)
  have hcard : 2 ≤ (P (I.cend P u)).card := by
    rcases cend_eq_or hP.valid.toIsState hu with e | e
    · rw [e, hl.2, I.K_card u hl.1.1]
    · exact (I.inQ_card P _ e).ge
  have h3 := card_lt_card hss
  have hsub : I.cst P u x ⊆ J P := fun g hg => by
    have := mem_sdiff.1 hg; exact (mem_union.1 (hc.2.2.1 this.1)).resolve_left this.2
  refine ⟨(I.edge_three x _ _ (hP.adm x) hc.2.1 (by omega)).2.1, by have := I.edge_card x _ _ (hP.adm x) hc.2.1; omega, hsub, ?_,
    (union_sdiff_of_subset hss.1).symm⟩
  ext g
  exact ⟨fun hg => mem_inter.2 ⟨(mem_sdiff.1 hg).1, hsub hg⟩, fun hg => mem_sdiff.2 ⟨(mem_inter.1 hg).1, (mem_J P g).1 (mem_inter.1 hg).2 _⟩⟩

/-- **commits stay**: if in a new regular state only agents of `U` move, to their top or their `K`, and agents `z_t` with `U_t ≠ ∅`, to `{b}` or `K`,
then the commits stay, provided that the committed agents and the costs of the commits are not touched -/
theorem commits_stay (P P' : State A G) (C : A → Option A) (hP : I.Maximal P) (hP' : I.Regular P') (hC : I.CSys P C)
    (mv : ∀ m, P' m ≠ P m → (I.InU P m ∧ (P' m = {I.a m} ∨ P' m = I.K m)) ∨ (I.ZU P m ∧ (P' m = {I.b m} ∨ P' m = I.K m)))
    (com : ∀ u x, C u = some x → P' u = P u ∧ I.cst P u x ⊆ J P' ∧ ∀ f, I.ZU P f → P' f = {I.b f} → ¬ I.K f ⊆ I.T3 x) :
    I.CSys P' C ∧ ∀ u x, C u = some x → I.cst P' u x = I.cst P u x := by
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  have uh' := fun {g : G} {x y : A} (h : g ∈ P' x) (h' : g ∈ P' y) => I.unique_holder P' hP'.valid.toIsState h h'
  have mild : ∀ m, P' m ≠ P m → I.Mild m := fun m hm => (mv m hm).elim (fun h => (I.inU_facts P m h.1).1) (·.1.1.1)
  -- `Q` is the same
  have Qst : ∀ q, I.InQ P q → P' q = P q := fun q hq => by
    by_contra e
    exact (mv q e).elim (fun h => I.inU_not_Q P q h.1 hq) fun h => I.frozen_not_Q P q h.1.frozen hq
  have Qeq : ∀ q, I.InQ P' q ↔ I.InQ P q := fun q => by
    refine ⟨fun hq => ?_, fun hq => by unfold InQ; rw [Qst q hq]; exact hq⟩
    by_contra hn
    have e : P' q ≠ P q := fun e => hn (by unfold InQ at hq ⊢; rwa [e] at hq)
    have hc := I.inQ_card P' q hq
    have : P' q = I.K q := by
      rcases mv q e with ⟨_, h | h⟩ | ⟨_, h | h⟩
      · rw [h] at hc; simp at hc
      · exact h
      · rw [h] at hc; simp at hc
      · exact h
    exact I.lazy_not_Q P' q ⟨mild q e, this⟩ hq
  have Cst : ∀ y, P' y = P y → I.nextC P' y = I.nextC P y := fun y hy => by
    have : (fun q => I.InQ P' q ∧ I.E P' q = P' y) = fun q => I.InQ P q ∧ I.E P q = P y := by
      funext q
      refine propext ⟨fun ⟨h1, h2⟩ => ⟨(Qeq q).1 h1, ?_⟩, fun ⟨h1, h2⟩ => ⟨(Qeq q).2 h1, ?_⟩⟩
      · unfold E at h2 ⊢; rwa [Qst q ((Qeq q).1 h1), hy] at h2
      · unfold E at h2 ⊢; rwa [Qst q h1, hy]
    unfold nextC
    have g : ∀ p p' : A → Prop, p = p' → ∀ (d : Decidable (∃ q, p q)) (d' : Decidable (∃ q, p' q)),
        @dite _ (∃ q, p q) d (fun h => some h.choose) (fun _ => none) = @dite _ (∃ q, p' q) d' (fun h => some h.choose) fun _ => none := by
      rintro p _ rfl d d'; rw [Subsingleton.elim d d']
    exact g _ _ this _ _
  have key : ∀ u x, C u = some x → I.IsCommit P' u x ∧ I.cst P' u x = I.cst P u x := by
    intro u x hu
    have hcm := hC.com u x hu
    obtain ⟨hl, hc, hss⟩ := id hcm
    obtain ⟨hue, hcJ, hk⟩ := com u x hu
    have hf := I.commit_facts P hP.toRegular u x hcm
    have huh := I.inU_host P u (Or.inr hl)
    have hl' : I.Lazy P' u := ⟨hl.1, hue.trans hl.2⟩
    have huh' := I.inU_host P' u (Or.inr hl')
    -- the chain of `u` is the same
    have hce := chainEnd_cend hP.valid.toIsState huh
    have hst : ∀ y, Relation.ReflTransGen (fun x y => I.nextC P x = some y) u y →
        P' y = P y ∧ Relation.ReflTransGen (fun x y => I.nextC P' x = some y) u y := fun y h => by
      induction h with
      | refl => exact ⟨hue, .refl⟩
      | tail _ h2 ih => exact ⟨Qst _ (I.nextC_some P _ _ h2).1, ih.2.tail ((Cst _ ih.1).trans h2)⟩
    have hze : I.cend P' u = I.cend P u := by
      obtain ⟨h1, h2⟩ := hst _ hce.1
      have h3 := chainEnd_cend hP'.valid.toIsState huh'
      -- both are ends of the chain
      have fn : ∀ a b, Relation.ReflTransGen (fun x y => I.nextC P' x = some y) a b → I.nextC P' b = none →
          ∀ c, Relation.ReflTransGen (fun x y => I.nextC P' x = some y) a c → I.nextC P' c = none → c = b := by
        intro a b h hb c h' hc
        induction h using Relation.ReflTransGen.head_induction_on with
        | refl =>
          rcases Relation.ReflTransGen.cases_head h' with e | ⟨d, hd, _⟩
          · exact e.symm
          · rw [hb] at hd; cases hd
        | head hd _ ih =>
          rcases Relation.ReflTransGen.cases_head h' with e | ⟨d', hd', hr⟩
          · subst e; rw [hc] at hd; cases hd
          · rw [hd] at hd'; cases hd'; exact ih hr
      exact fn u _ h2 ((Cst _ h1).trans hce.2) _ h3.1 h3.2
    set z := I.cend P u with hz
    have hzP : P' z = P z := (hst _ hce.1).1
    have hTe : ∀ g ∈ I.T3 x, g ∈ P z ∨ g ∈ J P' := fun g hg => by
      rw [hf.2.2.2.2] at hg; exact (mem_union.1 hg).imp id fun h => hcJ h
    have hxm : P' x = P x := by
      by_contra e
      have nx : ∀ g ∈ I.T3 x, g ∉ P' x := fun g hg h => (hTe g hg).elim (fun h' => hc.1 (uh' h (hzP ▸ h'))) fun h' => (mem_J P' g).1 h' x h
      have hb : I.b x ∈ I.T3 x := by simp [T3]
      have hcT : I.c x ∈ I.T3 x := by simp [T3]
      rcases mv x e with ⟨hU, _⟩ | ⟨_, h | h⟩
      · rcases hU with h | h
        · exact I.ne_ab x (singleton_injective (hf.1.symm.trans h.2.2))
        · exact I.K_ne_single x h.1.1 _ (h.2.symm.trans hf.1)
      · exact nx _ hb (by rw [h]; exact mem_singleton_self _)
      · exact nx _ hcT (by rw [h]; simp [K])
    have hsub : I.T3 x ⊆ P' z ∪ J P' := fun g hg => by rw [hzP]; exact mem_union.2 (hTe g hg)
    refine ⟨⟨hl', ?_, by rw [hze, hzP]; exact hss⟩, by unfold cst; rw [hze, hzP]⟩
    rw [hze]
    refine ⟨hc.1, by rw [hxm]; exact hc.2.1, hsub, fun y T hy hE hT => ?_⟩
    by_cases e : P' y = P y
    · exact hc.2.2.2 y T hy (e ▸ hE) hT
    -- a mover: its edge has two goods, and one of them was in its old base, or it is `K_y` for an agent that has fallen to `{b_y}`
    have hzf : I.Free P' z := (hze ▸ (cend_card hP'.valid.toIsState huh').1)
    have h2 := I.two_goods P' hP'.valid z hzf y T hE (hT.1.trans hsub)
    have hm := mild y e
    have meet : ∀ g ∈ T, g ∉ P y := fun g hg hgy => by
      rcases mem_union.1 (hc.2.2.1 (hT.1 hg)) with h' | h'
      · exact hy (uh hgy h')
      · exact (mem_J P g).1 h' y hgy
    have noK : P' y = I.K y → False := fun h => by rw [h, I.edge_lazy y hm] at hE; rw [hE] at h2; simp at h2
    rcases mv y e with ⟨hU, h | h⟩ | ⟨hz', h | h⟩
    · rw [h] at hE
      obtain ⟨hb, k, hk'⟩ := I.edge_mild_a y _ hm hE h2
      have hk' := mem_inter.1 hk'
      rcases hU with hs | hl
      · exact meet _ hb (by rw [hs.2.2]; exact mem_singleton_self _)
      · exact meet k hk'.1 (by rw [hl.2]; exact hk'.2)
    · exact noK h
    · rw [h] at hE
      rcases (I.edge_b y hm.1 _).1 hE with h' | h'
      · rw [h'] at h2; simp at h2
      · exact hk y hz' h (h'.1 ▸ hT.1)
    · exact noK h
  refine ⟨⟨fun u x hu => (key u x hu).1, fun u u' x x' hne hu hu' => ?_⟩, fun u x hu => (key u x hu).2⟩
  rw [(key u x hu).2, (key u' x' hu').2]; exact hC.disj u u' x x' hne hu hu'

/-- one more commit is an improvement -/
theorem one_more (P P' : State A G) (C : A → Option A) (hO : I.Optimal P C) (hP' : I.Regular P') (hS : I.Sig P = I.Sig P')
    (hC : I.CSys P' C) (v x : A) (hv : C v = none) (hx : I.IsCommit P' v x)
    (hd : ∀ u y, C u = some y → Disjoint (I.cst P' u y) (I.cst P' v x)) : False := by
  classical
  refine hO.max P' (Function.update C v (some x)) hP' ⟨fun u y h => ?_, fun u u' y y' hne h h' => ?_⟩ (Or.inr ⟨hS, Or.inl ?_⟩)
  · by_cases e : u = v
    · subst e; rw [Function.update_self] at h; cases h; exact hx
    · rw [Function.update_of_ne e] at h; exact hC.com u y h
  · by_cases e : u = v <;> by_cases e' : u' = v
    · exact absurd (e.trans e'.symm) hne
    · subst e; rw [Function.update_self] at h; cases h; rw [Function.update_of_ne e'] at h'; exact (hd u' y' h').symm
    · subst e'; rw [Function.update_self] at h'; cases h'; rw [Function.update_of_ne e] at h; exact hd u y h
    · rw [Function.update_of_ne e] at h; rw [Function.update_of_ne e'] at h'; exact hC.disj u u' y y' hne h h'
  · unfold nC
    refine card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_cases e : i = v
      · subst e; simp
      · rwa [Function.update_of_ne e]
    · have := hsub (mem_filter.2 ⟨mem_univ v, by simp⟩)
      simp only [mem_filter, mem_univ, true_and, hv] at this; cases this

/-- **a lazy node**: let `U_t ≠ ∅`, let the successor `p` of `z = z_t` be lazy and not committed, and let `b_z ∈ J` lie in no cost of a commit. Let
`z` take `b_z`, and let `p` get `t`. Then Σ and the commits stay, and there is one lazy agent less. -/
theorem lazy_node (P : State A G) (C : A → Option A) (hO : I.Optimal P C) (s : A → A) (hs : I.Succ P s) (z : A) (hz : I.ZU P z)
    (hp : I.Lazy P (s z)) (hCp : C (s z) = none) (hb : I.b z ∈ J P) (hk : ∃ k ∈ I.K z, k ∈ J P ∨ ∃ i, k ∈ P i ∧ (P i).card ≤ 2)
    (hcom : ∀ u x, C u = some x → I.b z ∉ I.cst P u x ∧ ¬ I.K z ⊆ I.T3 x) : False := by
  classical
  have hP := hO.maximal
  have hzU : ¬ I.InU P z := fun h => (I.inU_facts P z h).2.1 hz.frozen
  have hsz : s z ≠ z := fun e => hzU (e ▸ Or.inr hp)
  have hpf := (I.inU_facts P _ (Or.inr hp)).2.1
  have R : I.Run P s {z} s (fun y => P y) (fun _ => ∅) (some z) {I.b z} := by
    refine ⟨fun y hy => ?_, fun y hy y' hy' _ => ?_, fun _ _ _ _ _ => disjoint_empty_left _, fun y hy => ?_, fun y hy hf => ?_, fun w hw => ?_, fun f hf h y hy => ?_⟩ <;>
      try simp only [mem_singleton] at hy
    · subst hy; exact .base hz.frozen rfl rfl rfl
    · rw [hy, mem_singleton.1 hy']
    · exact Or.inl (by rw [hy])
    · subst hy; exact absurd hf hpf
    · cases hw
      refine ⟨mem_singleton_self _, fun y hy => by rw [mem_singleton.1 hy]; exact hsz, singleton_subset_iff.2 hb, fun _ _ => disjoint_empty_right _,
        Or.inr ⟨hz, rfl, hk⟩⟩
    · subst hy
      intro h'
      have := card_lt_card h'
      rw [hz.1.2, I.K_card f hf.1.1.1] at this; simp at this
  obtain ⟨P', hX, h1, h2, h3, h4, _⟩ := R.main hP hs
  have ht := (hs z _ hz.1.2 ⟨_, (hs z _ hz.1.2 (by obtain ⟨g, hg, hn⟩ := hz.frozen; rwa [singleton_injective (hz.1.2.symm.trans hg)])).1⟩).2.2 hz.2
  have ep : P' (s z) = {I.a (s z)} := by rw [h1 z (mem_singleton_self _), hz.1.2, ht.2]
  have ez : P' z = {I.b z} := h2 z rfl
  have mv : ∀ m, P' m ≠ P m → m = s z ∨ m = z := fun m hm => by
    rcases h3 m hm with ⟨y, hy, e⟩ | h
    · rw [← e, mem_singleton.1 hy]; exact Or.inl rfl
    · exact Or.inr (Option.some.inj h).symm
  have hR' := hX.regular hP.toRegular
  have hS : I.Sig P = I.Sig P' := le_antisymm (hX.sig_le hP.toRegular) (hP.max P' hR')
  have hcs := I.commits_stay P P' C hP hR' hO.csys (fun m hm => (h4 m (h3 m hm)).2) fun u x hu => by
    have hf := I.commit_facts P hP.toRegular u x (hO.csys.com u x hu)
    refine ⟨?_, fun g hg => (mem_J P' g).2 fun i hi => ?_, fun f hf' e => ?_⟩
    · by_contra hne
      rcases mv u hne with rfl | rfl
      · rw [hCp] at hu; cases hu
      · exact hzU (Or.inr (hO.csys.com _ x hu).1)
    · have hgJ := hf.2.2.1 hg
      by_cases e : P' i = P i
      · exact (mem_J P g).1 hgJ i (e ▸ hi)
      · rcases mv i e with rfl | rfl
        · rw [ep, ht.2, mem_singleton] at hi
          exact (mem_J P g).1 hgJ z (by rw [hz.1.2, hi]; exact mem_singleton_self _)
        · rw [ez, mem_singleton] at hi; exact (hcom u x hu).1 (hi ▸ hg)
    · have : f = z := by
        refine (mv f fun e' => ?_).resolve_left fun h => ?_
        · rw [e', hf'.1.2] at e; exact I.ne_ab f (singleton_injective e)
        · rw [h] at hf'; exact hpf hf'.frozen
      subst this; exact (hcom u x hu).2
  refine hO.max P' C hR' hcs.1 (Or.inr ⟨hS, Or.inr ⟨rfl, ?_⟩⟩)
  unfold Lam
  refine card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    by_cases e : P' i = P i
    · exact ⟨hi.1, e ▸ hi.2⟩
    · rcases mv i e with rfl | rfl
      · exact hp
      · exact absurd (hi.2.symm.trans ez) (I.K_ne_single _ hi.1.1 _)
  · have := hsub (mem_filter.2 ⟨mem_univ _, hp⟩)
    simp only [mem_filter, mem_univ, true_and] at this
    exact I.K_ne_single _ this.1.1 _ (this.2.symm.trans ep)

/-- **a claim on a soft agent**: a soft agent `v` has no claim on it with three goods of `J` outside the costs of the commits. Otherwise the claim contains
`K_v` strictly, `v` can take `K_v`, and the claim becomes a commit. -/
theorem soft_claim (P : State A G) (C : A → Option A) (hO : I.Optimal P C) (v x : A) (hv : I.Soft P v) (T : Finset G)
    (hc : I.Claim P v x T) (hTJ : T ⊆ J P) (hK : I.K v ⊂ T) (hcom : ∀ u y, C u = some y → Disjoint (I.cst P u y) T) : False := by
  classical
  have hP := hO.maximal
  have hKJ := hK.1.trans hTJ
  have hKc := I.K_card v hv.1.1
  have h3 : 3 ≤ T.card := by have := card_lt_card hK; omega
  have hx := I.edge_three x _ _ (hP.adm x) hc.2.1 h3
  have hCv : C v = none := by
    by_contra hne
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hne
    exact I.K_ne_single v hv.1.1 _ ((hO.csys.com v y hy).1.2.symm.trans hv.2.2)
  have hm := I.phi_mild v hv.1
  let P' : State A G := Function.update P v (I.K v)
  have e1 : P' v = I.K v := Function.update_self ..
  have e2 : ∀ i, i ≠ v → P' i = P i := fun i hi => Function.update_of_ne hi ..
  have mv : ∀ i, P' i ≠ P i → i = v := fun i hi => by by_contra h; exact hi (e2 i h)
  have hX : I.Exchange P P' := by
    refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, fun y g h1 h2 h3 => absurd ⟨g, h1, h2⟩ (mv y h3 ▸ hv.2.1), fun y hy => Or.inr ?_, fun y hy h3 => ?_, fun y hy => ?_⟩
    · by_cases e : i = v
      · rw [e, e1]; exact I.sub2 _ (I.cR _) (I.dR _)
      · rw [e2 i e]; exact hP.valid.sub i
    · have dK : ∀ i, Disjoint (I.K v) (P i) := fun i => disjoint_left.2 fun g hg => (mem_J P g).1 (hKJ hg) i
      by_cases e : i = v <;> by_cases e' : j = v
      · exact absurd (e.trans e'.symm) hij
      · rw [e, e1, e2 j e']; exact dK j
      · rw [e', e1, e2 i e]; exact (dK i).symm
      · rw [e2 i e, e2 j e']; exact hP.valid.disj i j hij
    · obtain rfl := mv y hy
      rw [e1, hv.2.2, hm.2.1, hm.2.2]
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv.1, rfl⟩)))), le_refl _, fun h => I.K_ne_single _ hv.1.1 _ h.2⟩
    · rw [mv y hy, e1] at h3; omega
    · obtain rfl := mv y hy.moves; exact absurd hy.frozen hv.2.1
  have hR' := hX.regular hP.toRegular
  have hS : I.Sig P = I.Sig P' := le_antisymm (hX.sig_le hP.toRegular) (hP.max P' hR')
  have hJ' : ∀ g ∈ J P, g ∉ I.K v → g ∈ J P' := fun g hg h => (mem_J P' g).2 fun i hi => by
    by_cases e : i = v
    · rw [e, e1] at hi; exact h hi
    · rw [e2 i e] at hi; exact (mem_J P g).1 hg i hi
  have hcs := I.commits_stay P P' C hP hR' hO.csys (fun m hm => by obtain rfl := mv m hm; exact Or.inl ⟨Or.inl hv, Or.inr e1⟩) fun u y hu => by
    refine ⟨e2 u (fun e => by rw [← e, hu] at hCv; cases hCv), fun g hg => hJ' g ((I.commit_facts P hP.toRegular u y (hO.csys.com u y hu)).2.2.1 hg)
      fun h => disjoint_left.1 (hcom u y hu) hg (hK.1 h), fun f hf e => ?_⟩
    have : f = v := mv f fun e' => by rw [e', hf.1.2] at e; exact I.ne_ab f (singleton_injective e)
    exact absurd (this ▸ hf.frozen) hv.2.1
  have hl' : I.Lazy P' v := ⟨hv.1, e1⟩
  have hvh' := I.inU_host P' v (Or.inr hl')
  have hsub : T ⊆ P' v ∪ J P' := fun g hg => by
    by_cases h : g ∈ I.K v
    · exact mem_union_left _ (e1 ▸ h)
    · exact mem_union_right _ (hJ' g (hTJ hg) h)
  have key : ∀ y T', y ≠ v → I.IsEdge y (P' y) T' → ¬ T' ⊂ T := fun y T' hy hE => hc.2.2.2 y T' hy (e2 y hy ▸ hE)
  have hce : I.cend P' v = v := by
    rcases Relation.ReflTransGen.cases_head (chainEnd_cend hR'.valid.toIsState hvh').1 with e | ⟨c, hc, _⟩
    · exact e.symm
    · obtain ⟨h1, h2⟩ := I.nextC_some P' v c hc
      refine absurd hK (key c _ (fun e => I.lazy_not_Q P' v hl' (e ▸ h1)) ?_)
      rw [← e1, ← h2]; exact (I.tab_edge _ _ _ h1).2 rfl
  refine I.one_more P P' C hO hR' hS hcs.1 v x hCv ⟨hl', ?_, by rw [hce, e1, ← hx.2.2]; exact hK⟩ fun u y hu => ?_
  · rw [hce, ← hx.2.2]; exact ⟨hc.1, by rw [e2 x hc.1]; exact hc.2.1, hsub, key⟩
  · rw [hcs.2 u y hu]; unfold cst; rw [hce, ← hx.2.2]; exact disjoint_of_subset_right sdiff_subset (hcom u y hu)

end Core
end EFX.K4
