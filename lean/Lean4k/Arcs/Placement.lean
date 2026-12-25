import Lean4k.Arcs.Giving
/-! # Arcs: the placement lemma -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

section
variable {I} {P : State A G} (hP : I.Maximal P) {m : A} (hm : I.Host P m)
include hP hm

/-- `m` cannot be the exit of its own path arc -/
theorem no_self_arc {g : G} (hg : g ∈ J P) {q : A} (h : I.GPath P g (I.cend P m) q) {T : Finset G}
    (hT : T = P q ∨ ∃ h ∈ P q, T = {h, g}) : ¬ I.IsEdge m (P m) T := by
  intro hE
  obtain ⟨⟨f, hf, hr⟩, _⟩ := give_path hP hm hg h hT
  have hqd : I.InQ P q := by
    rcases Relation.TransGen.tail'_iff.1 h with ⟨c, _, hc⟩; exact hc.1
  have hT2 := I.two_goods P hP.valid q (I.free_of_card P q (I.inQ_card P q hqd).ge) m T hE (by
    rcases hT with rfl | ⟨k, hk, rfl⟩
    · exact subset_union_left
    · exact insert_subset (mem_union_left _ hk) (singleton_subset_iff.2 (mem_union_right _ hg)))
  have hc : T.card ≤ 2 := by
    rcases hT with rfl | ⟨h, _, rfl⟩
    exacts [(I.inQ_card P q hqd).le, card_le_two]
  have hmf : f m = none := by
    cases hc' : f m with
    | none => rfl
    | some B => exact absurd rfl (hf.dom m B hc').2.1
  refine Exists.elim (I.apply_moves P hP.valid.toIsState (fun (_ : Unit) y B => f y = some B ∨ (y = m ∧ B = T)) (fun _ => univ)
    (fun _ y B hy => ?_) (fun _ _ _ _ => subset_univ _) (fun i j _ _ _ _ _ _ hij => absurd rfl hij) (fun _ y y' B B' hy hy' hne => ?_)
    (fun _ _ y B B' hy hy' => ?_) (fun _ y B x z hy hx hz => ?_)) fun P' ⟨st, e1, e2⟩ => ?_
  · rcases hy with hy | ⟨e, rfl⟩
    · obtain ⟨hd, hne, hB⟩ := hf.dom y B hy
      have hq := (I.desc_root P m y hd).resolve_left hne
      rcases hB with rfl | ⟨k, hk, rfl⟩
      exacts [sdiff_subset, I.adm_sub y (I.pair_adm y _ hq k hk).1]
    · rw [e]; exact I.edge_sub m hE
  · rcases hy with hy | ⟨rfl, rfl⟩ <;> rcases hy' with hy' | ⟨rfl, rfl⟩
    · exact hf.disj y y' B B' hne hy hy'
    · exact hf.wdisj y B hy
    · exact (hf.wdisj y' B' hy').symm
    · exact absurd rfl hne
  · rcases hy with hy | ⟨rfl, rfl⟩ <;> rcases hy' with hy' | ⟨e, rfl⟩
    · rw [hy] at hy'; exact Option.some.inj hy'
    · rw [e, hmf] at hy; cases hy
    · rw [hmf] at hy'; cases hy'
    · rfl
  · by_cases hzm : z = m
    · exact ⟨(), T, Or.inr ⟨hzm, rfl⟩⟩
    · cases hfz : f z with
      | some B' => exact ⟨(), B', Or.inl rfl⟩
      | none =>
        have := hf.fresh z x hz hzm hfz
        rcases hy with hy | ⟨rfl, rfl⟩
        exacts [absurd hx (this.2 y B hy), absurd hx this.1]
  · have dom : ∀ y B, f y = some B → I.InQ P y ∧ I.Adm y B ∧ I.phi y (P y) ≤ I.phi y B ∧ B.card ≤ 2 := fun y B hy => by
      obtain ⟨hd, hne, hB⟩ := hf.dom y B hy
      have hq := (I.desc_root P m y hd).resolve_left hne
      refine ⟨hq, ?_⟩
      rcases hB with rfl | ⟨k, hk, rfl⟩
      · exact ⟨I.edge_adm y _ _ (hP.adm y) ((I.tab_edge y _ _ hq).2 rfl), (edge_rise hP hm y hq).le, (I.E_card P y hq).le⟩
      · have := I.pair_adm y _ hq k hk; exact ⟨this.1, this.2.1, card_le_two⟩
    have cs : ∀ y, (∃ B, f y = some B ∧ P' y = B) ∨ (y = m ∧ P' y = T) ∨ P' y = P y := fun y => by
      by_cases hy : y = m
      · exact Or.inr (Or.inl ⟨hy, e1 () y T (Or.inr ⟨hy, rfl⟩)⟩)
      · cases hfy : f y with
        | some B => exact Or.inl ⟨B, rfl, e1 () y B (Or.inl hfy)⟩
        | none =>
          refine Or.inr (Or.inr (e2 y fun _ B h => ?_))
          rcases h with h | h
          · rw [hfy] at h; cases h
          · exact hy h.1
    have le : I.phi m (P m) ≤ I.phi m T := by
      by_cases hk : I.KEdge m (P m) T
      · exact (I.P2K m _ _ hk).ge
      · exact (I.P2 m _ _ (hP.adm m) hE hk).le
    obtain ⟨c, B, h1, h2⟩ := hf.rise hr
    refine hP.no_free_exchange I st (fun y hy => ?_) (fun y hl e => ?_) (fun y => ?_) (fun y => ?_) (fun y hy => ?_) c
      (by rw [e1 () c B (Or.inl h1)]; exact h2)
    · rcases cs y with ⟨B, h, _⟩ | ⟨rfl, _⟩ | h
      · exact I.free_of_card P y (I.inQ_card P y (dom y B h).1).ge
      · exact hm.1
      · exact absurd h hy
    · rcases cs y with ⟨B, h, _⟩ | ⟨rfl, h1⟩ | h
      · exact I.lazy_not_Q P y hl (dom y B h).1
      · rw [h1] at e; rw [e] at hT2; simp at hT2
      · rw [h, hl.2] at e; exact I.K_ne_single y hl.1.1 _ e
    · rcases cs y with ⟨B, h, e⟩ | ⟨rfl, e⟩ | e <;> rw [e]
      exacts [(dom y B h).2.1, I.edge_adm y _ _ (hP.adm y) hE, hP.adm y]
    · rcases cs y with ⟨B, h, e⟩ | ⟨rfl, e⟩ | e <;> rw [e]
      exacts [(dom y B h).2.2.1, le]
    · rcases cs y with ⟨B, h, e⟩ | ⟨rfl, e⟩ | e
      · rw [e]; exact (dom y B h).2.2.2
      · rw [e]; exact hc
      · exact absurd e hy

/-- from an agent of the zone go down along a `g`-path as long as possible -/
theorem descend (g : G) (hg : g ∈ J P) (q : A) : ∃ y, Relation.ReflTransGen (I.GStep P g) q y ∧ ∀ c, ¬ I.GStep P g y c := by
  have : Std.Irrefl fun x y => Relation.TransGen (I.Child P) y x := ⟨fun q => I.no_child_cycle P hP q⟩
  have : IsTrans A fun x y => Relation.TransGen (I.Child P) y x := ⟨fun _ _ _ h h' => h'.trans h⟩
  have wf : WellFounded fun x y => Relation.TransGen (I.Child P) y x := Finite.wellFounded_of_trans_of_irrefl _
  induction q using wf.induction with
  | _ q ih =>
    by_cases h : ∃ c, I.GStep P g q c
    · obtain ⟨c, hc⟩ := h
      obtain ⟨y, h1, h2⟩ := ih c (Relation.TransGen.single (gstep_child hP hm g hg q c hc))
      exact ⟨y, Relation.ReflTransGen.head hc h1, h2⟩
    · push Not at h; exact ⟨q, .refl, h⟩

/-- paths for different goods have different ends -/
theorem gpath_unique (g g' : G) (hg : g ∈ J P) (hg' : g' ∈ J P) (y : A) (h : I.GPath P g (I.cend P m) y) (h' : I.GPath P g' (I.cend P m) y) :
    g = g' := by
  set e := I.cend P m with he
  have hno : ∀ {g}, g ∈ J P → ¬ I.GPath P g e e := fun hg h => I.no_child_cycle P hP e (gpath_desc hP hm _ hg _ _ h)
  have key : ∃ c, I.GStep P g e c ∧ I.GStep P g' e c := by
    induction h with
    | @single y hs =>
      rcases Relation.TransGen.tail'_iff.1 h' with ⟨p, hp, hs'⟩
      have hpe := I.parent_unique P hP _ _ _ (gstep_child hP hm g hg _ _ hs) (gstep_child hP hm g' hg' _ _ hs')
      exact ⟨y, hs, by rw [hpe]; exact hs'⟩
    | @tail p y hp hs ih =>
      rcases Relation.TransGen.tail'_iff.1 h' with ⟨p', hp', hs'⟩
      have hpe := I.parent_unique P hP _ _ _ (gstep_child hP hm g hg _ _ hs) (gstep_child hP hm g' hg' _ _ hs')
      subst hpe
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 hp' with h1 | h1
      · rw [h1] at hp; exact absurd hp (hno hg)
      · exact ih h1
  obtain ⟨c, h1, h2⟩ := key
  by_contra hne
  refine cend_last hP.valid.toIsState hm c h1.1 (eq_of_subset_of_card_le (fun x hx => ?_) ?_)
  · rcases mem_union.1 (h1.2 hx) with h3 | h3
    · exact h3
    · rcases mem_union.1 (h2.2 hx) with h4 | h4
      · exact h4
      · exact absurd ((mem_singleton.1 h3).symm.trans (mem_singleton.1 h4)) hne
  · rw [I.E_card P c h1.1]; exact (cend_card hP.valid.toIsState hm).2

/-- **the placement lemma**. If every arc of `m` with a cost in `Y ⊆ J` goes to an agent of a set `N` of soft agents and does not have the
edge `B_{e(m)}`, then `Y` can be distributed (`hb i` goes to `i`) to agents in the zone of `m` and to agents of `N`, so that no bundle
strictly contains an edge of another agent. -/
theorem placement (Y : Finset G) (hY : Y ⊆ J P) (N : Finset A) (hN : ∀ j ∈ N, I.Soft P j ∧ j ≠ m)
    (hno : ∀ α, I.IsArc P m α → α.D ⊆ Y → α.x ∈ N ∧ α.T ≠ P (I.cend P m)) :
    ∃ hb : A → Finset G, (∀ i, hb i ⊆ Y) ∧ (∀ i j, i ≠ j → Disjoint (hb i) (hb j)) ∧ (∀ g ∈ Y, ∃ i, g ∈ hb i) ∧
      (∀ i, hb i ≠ ∅ → I.Desc P m i ∨ i ∈ N) ∧ ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P i ∪ hb i := by
  classical
  have nJ : ∀ {g i}, g ∈ J P → g ∉ P i := fun {g i} h => (mem_J P g).1 h i
  have st := hP.valid.toIsState
  set z := I.cend P m with hzdef
  have hzm : I.Desc P m z := I.desc_cend P st m hm
  obtain ⟨hzf, hzc⟩ := cend_card st hm
  have hzN : z ∉ N := fun h => by
    rcases cend_eq_or st hm with e | e
    · exact (hN z h).2 e
    · exact I.inU_not_Q P z (Or.inl (hN z h).1) e
  -- the goods of Δ and the ends of their paths
  let Dl : G → Prop := fun g => g ∈ Y ∧ ∃ c, I.GStep P g z c
  have hosts : ∀ g, ∃ y, Dl g → I.GPath P g z y ∧ ∀ c, ¬ I.GStep P g y c := by
    intro g
    by_cases hg : Dl g
    · obtain ⟨hgY, c, hc⟩ := hg
      obtain ⟨y, h1, h2⟩ := descend hP hm g (hY hgY) c
      exact ⟨y, fun _ => ⟨Relation.TransGen.head' hc h1, h2⟩⟩
    · exact ⟨z, fun h => absurd h hg⟩
  choose yy hyy using hosts
  have yd : ∀ g, Dl g → Relation.TransGen (I.Child P) z (yy g) := fun g hg => gpath_desc hP hm g (hY hg.1) _ _ (hyy g hg).1
  have yQ : ∀ g, Dl g → I.InQ P (yy g) ∧ yy g ≠ z := fun g hg => by
    obtain ⟨c, _, hc⟩ := Relation.TransGen.tail'_iff.1 (yd g hg)
    exact ⟨hc.1, fun e => I.no_child_cycle P hP z (by have := yd g hg; rwa [e] at this)⟩
  have yinj : ∀ g g', Dl g → Dl g' → yy g = yy g' → g = g' := fun g g' hg hg' e =>
    gpath_unique hP hm g g' (hY hg.1) (hY hg'.1) _ (hyy g hg).1 (e ▸ (hyy g' hg').1)
  -- the first map, and what a bundle gets by it
  let X0 : G → A := fun g => if Dl g then yy g else z
  have x2 : ∀ g, Dl g → X0 g = yy g := fun g h => if_pos h
  have x3 : ∀ g, ¬ Dl g → X0 g = z := fun g h => if_neg h
  have fz : ∀ g, X0 g = z → ¬ Dl g := fun g hg h => (yQ g h).2 ((x2 g h).symm.trans hg)
  have fy : ∀ g, Dl g → ∀ g', X0 g' = yy g → g' = g := fun g hg g' hg' => by
    by_cases hD : Dl g'
    · exact yinj g' g hD hg ((x2 g' hD).symm.trans hg')
    · exact absurd (hg'.symm.trans (x3 g' hD)) (yQ g hg).2
  let bun : A → Finset G := fun i => P i ∪ Y.filter fun g => X0 g = i
  -- shields
  let Take : A → G → Prop := fun x g => x ∈ N ∧ g ∈ Y ∧ I.K x ⊂ bun (X0 g) ∧ (X0 g = z → g ∈ I.K x)
  have hw : ∃ w : A → Option G, (∀ x g, w x = some g → Take x g) ∧ ∀ x, (∃ g, Take x g) → ∃ g, w x = some g := by
    refine ⟨fun x => if h : ∃ g, Take x g then some h.choose else none, fun x g h => ?_, fun x h => ⟨h.choose, dif_pos h⟩⟩
    dsimp only at h
    split_ifs at h with h'
    rw [← Option.some.inj h]; exact h'.choose_spec
  obtain ⟨w, w1, w2⟩ := hw
  let X : G → A := fun g => if h : ∃ x, w x = some g then h.choose else X0 g
  have X1 : ∀ g i, X g = i → w i = some g ∨ (X0 g = i ∧ ∀ x, w x ≠ some g) := by
    intro g i hg
    by_cases h : ∃ x, w x = some g
    · simp only [X, dif_pos h] at hg; exact Or.inl (hg ▸ h.choose_spec)
    · simp only [X, dif_neg h] at hg; exact Or.inr ⟨hg, fun x hx => h ⟨x, hx⟩⟩
  have wN : ∀ i, i ∉ N → ∀ g, X g = i → X0 g = i ∧ ∀ x, w x ≠ some g := fun i hi g hg =>
    (X1 g i hg).resolve_left fun h => hi (w1 i g h).1
  -- a member of N whose K lies strictly inside a bundle has taken a good of this bundle
  have bunJ : ∀ i j g, g ∈ bun i → g ∈ bun j → i = j := fun i j g h h' => by
    rcases mem_union.1 h with h | h <;> rcases mem_union.1 h' with h' | h'
    · exact I.unique_holder P st h h'
    · exact absurd h (nJ (hY (mem_filter.1 h').1))
    · exact absurd h' (nJ (hY (mem_filter.1 h).1))
    · exact (mem_filter.1 h).2.symm.trans (mem_filter.1 h').2
  have shield : ∀ x g, Take x g → ∃ g', w x = some g' ∧ X0 g' = X0 g ∧ (X0 g = z → g' ∈ I.K x) := by
    intro x g h
    obtain ⟨g', hg'⟩ := w2 x ⟨g, h⟩
    have h' := w1 x g' hg'
    obtain ⟨k, hk⟩ := card_pos.1 (by rw [I.K_card x (hN x h.1).1.1.1]; omega : 0 < (I.K x).card)
    have e : X0 g' = X0 g := bunJ _ _ k (h'.2.2.1.1 hk) (h.2.2.1.1 hk)
    exact ⟨g', hg', e, fun hz => h'.2.2.2 (e.trans hz)⟩
  have mh : ∀ i g, g ∈ (Y.filter fun g => X g = i) ↔ g ∈ Y ∧ X g = i := fun i g => mem_filter
  refine ⟨fun i => Y.filter fun g => X g = i, fun i => filter_subset _ _, fun i j hij => disjoint_left.2 fun g hg hg' =>
    hij (((mh i g).1 hg).2.symm.trans ((mh j g).1 hg').2), fun g hg => ⟨X g, (mh _ g).2 ⟨hg, rfl⟩⟩, fun i hi => ?_, fun i j T hij hE hss => ?_⟩
  · obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.2 hi
    have hg := (mh i g).1 hg
    by_cases hiN : i ∈ N
    · exact Or.inr hiN
    left
    rw [← (wN i hiN g hg.2).1]
    by_cases hD : Dl g
    · rw [x2 g hD]; exact hzm.trans (yd g hD).to_reflTransGen
    · rw [x3 g hD]; exact hzm
  by_cases hiz : i = z
  · -- the bundle of `e(m)`
    subst hiz
    set B := P z ∪ Y.filter (fun g => X g = z) with hBdef
    have hBJ : B ⊆ P z ∪ J P := union_subset_union_right ((filter_subset _ _).trans hY)
    have hB : ∀ g ∈ B, g ∉ P z → g ∈ Y ∧ X0 g = z ∧ ∀ x, w x ≠ some g := fun g hg h => by
      have := (mh z g).1 ((mem_union.1 hg).resolve_left h); exact ⟨this.1, wN z hzN g this.2⟩
    have hbB : B ⊆ bun z := fun g hg => by
      by_cases h : g ∈ P z
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.2 ⟨(hB g hg h).1, (hB g hg h).2.1⟩)
    have hne : (univ.filter fun T : Finset G => T ⊂ B ∧ ∃ x, x ≠ z ∧ I.IsEdge x (P x) T).Nonempty :=
      ⟨T, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hss, j, hij.symm, hE⟩⟩
    obtain ⟨T₀, hT₀, hmin⟩ := exists_min_image _ card hne
    simp only [mem_filter, mem_univ, true_and] at hT₀ hmin
    obtain ⟨hTB, x, hxz, hxE⟩ := hT₀
    have hsub := hTB.1.trans hBJ
    have hT2 := I.two_goods P hP.valid z hzf x T₀ hxE hsub
    have hcl : I.Claim P z x T₀ := ⟨hxz, hxE, hsub, fun y T' hy hE' hss' => by
      have h5 : T'.card < T₀.card := card_lt_card hss'
      have := hmin T' ⟨hss'.trans hTB, y, hy, hE'⟩; omega⟩
    by_cases hxQ : I.InQ P x
    · have hTE : T₀ = I.E P x := (I.tab_edge _ _ _ hxQ).1 hxE
      have hch : I.Child P z x := ⟨hxQ, hTE ▸ hsub⟩
      have : ¬ T₀ ⊆ P z := fun h => cend_last st hm x hxQ (hTE ▸ eq_of_subset_of_card_le h (by rw [hTE, I.E_card P x hxQ]; exact hzc))
      obtain ⟨g, hg, hgz⟩ := not_subset.1 this
      have hgB := hB g (hTB.1 hg) hgz
      refine fz g hgB.2.1 ⟨hgB.1, x, hxQ, ?_⟩
      have ht := I.child_top P hP z x hch
      have h5 : ({I.tq P x, g} : Finset G) ⊆ I.E P x :=
        insert_subset (I.tq_mem P x hxQ) (singleton_subset_iff.2 (hTE ▸ hg))
      rw [← eq_of_subset_of_card_le h5 (by rw [I.E_card P x hxQ, card_pair (fun e => hgz (by rw [← e]; exact ht))])]
      exact insert_subset (mem_union_left _ ht) subset_union_right
    · have hxm : x ≠ m := by
        rintro rfl
        have hx1 : (P x).card = 2 := by
          by_contra h
          exact hxz (cend_one st hm (by have := hm.2.1; omega)).symm
        by_cases hU : I.InU P x
        · have := (I.inU_edge P x hU T₀ hxE hT2).1
          rw [this.2.2] at hx1; simp at hx1
        · exact hxQ (I.tab_of_live x _ (hP.adm x) hx1.ge (fun hs => I.no_edge_safe x _ T₀ hs hxE) fun hk => hU (Or.inr hk))
      have hα := hno ⟨x, T₀, T₀ ∩ J P⟩ ⟨hxm, hxQ, Or.inl ⟨hcl, rfl⟩⟩ fun g hg => by
        have := mem_inter.1 hg; exact (hB g (hTB.1 this.1) (nJ this.2)).1
      have hs := (hN x hα.1).1
      have hTK := (I.inU_edge P x (Or.inl hs) T₀ hxE hT2).2
      have : ¬ T₀ ⊆ P z := fun h => hα.2 (eq_of_subset_of_card_le h (by rw [hTK, I.K_card x hs.1.1]; exact hzc))
      obtain ⟨g, hg, hgz⟩ := not_subset.1 this
      have hgB := hB g (hTB.1 hg) hgz
      obtain ⟨g', h1, h2, h3⟩ := shield x g ⟨hα.1, hgB.1, by rw [hgB.2.1, ← hTK]; exact lt_of_lt_of_le hTB hbB, fun _ => hTK ▸ hg⟩
      have h4 := hTB.1 (hTK ▸ h3 hgB.2.1)
      exact (hB g' h4 (nJ (hY (w1 x g' h1).2.1))).2.2 x h1
  by_cases hiy : ∃ g, Dl g ∧ i = yy g
  · -- the bundle of the end `y_g` of a path
    obtain ⟨g, hg, rfl⟩ := hiy
    have hgJ := hY hg.1
    have hyQ := (yQ g hg).1
    have hyf := I.free_of_card P _ (I.inQ_card P _ hyQ).ge
    have hyN : yy g ∉ N := fun h => I.inU_not_Q P _ (Or.inl (hN _ h).1) hyQ
    set B := P (yy g) ∪ Y.filter (fun g' => X g' = yy g) with hBdef
    have hBs : ∀ g' ∈ B, g' ∈ P (yy g) ∨ (g' = g ∧ ∀ x, w x ≠ some g) := fun g' hg' => by
      refine (mem_union.1 hg').imp id fun h => ?_
      have h := wN _ hyN g' ((mh _ g').1 h).2
      have e := fy g hg g' h.1
      exact ⟨e, e ▸ h.2⟩
    have hsub : B ⊆ P (yy g) ∪ {g} := fun g' h => mem_union.2 ((hBs g' h).imp id fun h => mem_singleton.2 h.1)
    have hT2 := I.two_goods P hP.valid _ hyf j T hE (hss.1.trans (hsub.trans (union_subset_union_right (singleton_subset_iff.2 hgJ))))
    have hcT := card_lt_card hss
    have hgB : g ∈ B := by
      by_contra h
      have : B ⊆ P (yy g) := fun g' h' => (hBs g' h').resolve_right fun e => h (e.1 ▸ h')
      have := card_le_card this; rw [I.inQ_card P _ hyQ] at this; omega
    have hgw : ∀ x, w x ≠ some g := ((hBs g hgB).resolve_left (nJ hgJ)).2
    have hcB := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_singleton, I.inQ_card P _ hyQ] at hcB
    have hTs : ∀ g' ∈ T, g' ∈ P (yy g) ∨ g' = g := fun g' h => (hBs g' (hss.1 h)).imp id (·.1)
    have hcase : T = P (yy g) ∨ ∃ h ∈ P (yy g), T = {h, g} := by
      by_cases hgT : g ∈ T
      · right
        obtain ⟨h, hh⟩ : ∃ h, T.erase g = {h} := card_eq_one.1 (by rw [card_erase_of_mem hgT]; omega)
        have hh' : h ∈ T.erase g := by rw [hh]; exact mem_singleton_self h
        refine ⟨h, (hTs h (mem_of_mem_erase hh')).resolve_right (ne_of_mem_erase hh'), ?_⟩
        rw [← insert_erase hgT, hh, pair_comm]
      · left
        exact eq_of_subset_of_card_le (fun g' h => (hTs g' h).resolve_right fun e => hgT (e ▸ h)) (by rw [I.inQ_card P _ hyQ]; exact hT2)
    by_cases hjQ : I.InQ P j
    · have hTE : T = I.E P j := (I.tab_edge _ _ _ hjQ).1 hE
      exact (hyy g hg).2 j ⟨hjQ, hTE ▸ hss.1.trans hsub⟩
    · by_cases hjm : j = m
      · subst hjm; exact no_self_arc hP hm hgJ (hyy g hg).1 hcase hE
      · have := (hno ⟨j, T, {g}⟩ ⟨hjm, hjQ, Or.inr ⟨g, hgJ, yy g, (hyy g hg).1, hE, hcase, rfl⟩⟩ (singleton_subset_iff.2 hg.1)).1
        have hTK := (I.inU_edge P j (Or.inl (hN j this).1) T hE hT2).2
        have hB' : B ⊆ bun (X0 g) := by
          rw [x2 g hg]
          exact fun g' h => (mem_union.1 h).elim (fun h => mem_union_left _ h) fun h => by
            have h := (mh _ g').1 h
            exact mem_union_right _ (mem_filter.2 ⟨h.1, (wN _ hyN g' h.2).1⟩)
        obtain ⟨g', h1, h2, _⟩ := shield j g ⟨this, hg.1, by rw [← hTK]; exact lt_of_lt_of_le hss hB',
          fun e => absurd ((x2 g hg).symm.trans e) (yQ g hg).2⟩
        exact hgw j (fy g hg g' (h2.trans (x2 g hg)) ▸ h1)
  by_cases hiN : i ∈ N
  · have hs := (hN i hiN).1
    have hB : ∀ g ∈ P i ∪ Y.filter (fun g => X g = i), g ∈ P i ∨ (g ∈ Y ∧ w i = some g) := fun g hg => by
      refine (mem_union.1 hg).imp id fun h => ?_
      have h := (mh i g).1 h
      refine ⟨h.1, (X1 g i h.2).resolve_right fun h' => ?_⟩
      by_cases hD : Dl g
      · exact hiy ⟨g, hD, h'.1.symm.trans (x2 g hD)⟩
      · exact hiz (h'.1.symm.trans (x3 g hD))
    refine I.small_ok P _ ?_ (fun g hg => I.not_needed P hP.valid i hs.2.1 g (mem_union.2 ((hB g hg).imp id fun h => hY h.1))) j T hE hss
    have : ∃ g0, P i ∪ Y.filter (fun g => X g = i) ⊆ insert g0 (P i) := by
      cases hwi : w i with
      | none => exact ⟨I.b i, fun g hg => (hB g hg).elim (fun h => mem_insert_of_mem h) fun h => by rw [hwi] at h; cases h.2⟩
      | some g0 =>
        exact ⟨g0, fun g hg => (hB g hg).elim (fun h => mem_insert_of_mem h) fun h => by
          rw [hwi] at h; rw [Option.some.inj h.2]; exact mem_insert_self _ _⟩
    obtain ⟨g0, h⟩ := this
    refine (card_le_card h).trans ((card_insert_le _ _).trans ?_)
    rw [hs.2.2]; simp
  · refine hP.valid.v3 i j T hij hE (lt_of_lt_of_le hss fun g hg => ?_)
    refine (mem_union.1 hg).resolve_right fun h => ?_
    have h' := wN i hiN g ((mh i g).1 h).2
    by_cases hD : Dl g
    · exact hiy ⟨g, hD, h'.1.symm.trans (x2 g hD)⟩
    · exact hiz (h'.1.symm.trans (x3 g hD))
end

end Core
end EFX.K4
