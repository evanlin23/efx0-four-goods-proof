import Lean4k.S6.SelfLand
/-! # Lemma 6.3: placement and arcs -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- from `q` go down to children `q'` with `E_{q'} ⊆ B_q ∪ {g}` as long as there is one -/
theorem descend (P : State A G) (hP : I.Max2 P) (g : G) (q : A) : ∃ l y, y ∈ (q :: l).getLast? ∧ List.IsChain (I.Child P) (q :: l) ∧
    List.IsChain (fun p q => I.E P q ⊆ P p ∪ {g}) (q :: l) ∧ ∀ c, I.Child P y c → ¬ I.E P c ⊆ P y ∪ {g} := by
  induction q using (I.chain_wf P hP).induction with
  | _ q ih =>
    by_cases h : ∃ c, I.Child P q c ∧ I.E P c ⊆ P q ∪ {g}
    · obtain ⟨c, hc, hE⟩ := h
      obtain ⟨l, y, h1, h2, h3, h4⟩ := ih c (Relation.TransGen.single hc)
      exact ⟨c :: l, y, by rw [List.getLast?_cons_cons]; exact h1, List.isChain_cons_cons.2 ⟨hc, h2⟩, List.isChain_cons_cons.2 ⟨hE, h3⟩, h4⟩
    · push Not at h
      exact ⟨[], q, by simp, by simp, by simp, h⟩

/-- two children of `z` with a common descendant are equal -/
theorem child_unique (P : State A G) (hP : I.Max2 P) (z c c' y : A) (hc : I.Child P z c) (hc' : I.Child P z c') (h : I.Desc P c y)
    (h' : I.Desc P c' y) : c = c' := by
  have key : ∀ c c', I.Child P z c → I.Child P z c' → I.Desc P c c' → c = c' := by
    intro c c' hc hc' h
    rcases Relation.ReflTransGen.cases_tail h with e | ⟨p, hp, hp'⟩
    · exact e.symm
    · rw [I.parent_unique P hP.toTT p z c' hp' hc'] at hp
      exact absurd (Relation.TransGen.head' hc hp) (I.lemma4_5b P hP z)
  induction h with
  | refl => exact (key c' c hc' hc h').symm
  | @tail p y hp hpy ih =>
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨p', hp', hpy'⟩
    · exact key c c' hc hc' (e ▸ hp.tail hpy)
    · rw [I.parent_unique P hP.toTT p' p y hpy' hpy] at hp'; exact ih hp'

/-- **Lemma 6.3.** `hb i` are the goods of `J` that agent `i` holds, `Y` the goods of `J` that nobody holds. Conclusions (b), (c), (d); (a) is excluded
by `hns`. The lemma is stated for `v ∈ S` as well; this gives 6.1. -/
theorem lemma6_3' (P : State A G) (hP : I.Max2 P) (hns : ¬ I.HasSplit P) (v : A) (hv : I.InS P v ∨ I.InU P v) (Y : Finset G)
    (hb : A → Finset G) (hY : Y ⊆ J P) (hcov : ∀ g ∈ J P, g ∈ Y ∨ ∃ i, g ∈ hb i) (hz : ∀ i, I.Desc P v i → hb i = ∅)
    (hfr : ∀ i, hb i ≠ ∅ → I.Free P i)
    (hok : ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P i ∪ hb i) (N : Finset A) (hN : ∀ j ∈ N, I.Soft P j ∧ j ≠ v ∧ hb j = ∅) :
    (∃ α, I.IsOption P v α ∧ α.D ⊆ Y) ∨
    (∃ α, I.IsLanding P v α ∧ α.D ⊆ Y ∧ (α.x ∉ N ∨ I.IsIII P v α)) ∨
    (∃ j, I.Soft P j ∧ j ∉ N ∧ j ≠ v ∧ I.K j ⊆ Y) := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hno, hnl, hnk⟩ := hcon
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  have nJ : ∀ {g i}, g ∈ J P → g ∉ P i := fun {g i} h => (mem_J P g).1 h i
  set z := I.cend P v with hzdef
  have hzv : I.Desc P v z := I.desc_cend P hP v
  have hzc : (P z).card ≤ 2 := by
    rcases I.cend_eq_or P hP v with e | e
    · rw [hzdef, e]; rcases hv with h | h
      · rw [h.2.2.1]; omega
      · exact (I.inU_card P v h).2
    · exact (I.inQ_card P _ e.1).le
  have hzf : I.Free P z := I.host_free P hP v hv
  have softQ : ∀ {j}, I.Soft P j → ¬ I.InQ P j := fun h => I.inU_not_Q P _ (Or.inl h)
  have hzN : z ∉ N := fun h => by
    rcases I.cend_eq_or P hP v with e | e
    · exact (hN z h).2.1 e
    · exact softQ (hN z h).1 e.1
  -- the goods of Δ and their hosts
  let Dl : G → Prop := fun g => g ∈ Y ∧ ∃ c, I.Child P z c ∧ g ∈ I.E P c
  have hosts : ∀ g, ∃ y, Dl g → ∃ l c, y ∈ l.getLast? ∧ List.IsChain (I.Child P) (z :: l) ∧
      List.IsChain (fun p q => I.E P q ⊆ P p ∪ {g}) (z :: l) ∧ (∀ c, I.Child P y c → ¬ I.E P c ⊆ P y ∪ {g}) ∧
      I.Child P z c ∧ g ∈ I.E P c ∧ I.Desc P c y := by
    intro g
    by_cases hg : Dl g
    swap
    · exact ⟨z, fun h => absurd h hg⟩
    obtain ⟨hgY, c, hc, hgE⟩ := hg
    obtain ⟨l, y, h1, h2, h3, h4⟩ := I.descend P hP g c
    have hE : I.E P c ⊆ P z ∪ {g} := by
      have ht := I.child_top P z c hc
      have hne : I.tq P c ≠ g := fun e => nJ (hY hgY) (e ▸ ht)
      have h5 : ({I.tq P c, g} : Finset G) ⊆ I.E P c := by
        intro x hx; rcases mem_insert.1 hx with rfl | hx
        · exact I.tq_mem P c hc.2.1.1
        · rw [mem_singleton.1 hx]; exact hgE
      rw [← eq_of_subset_of_card_le h5 (by rw [I.E_card P c hc.2.1.1, card_pair hne])]
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact mem_union_left _ ht
      · exact mem_union_right _ hx
    refine ⟨y, fun _ => ⟨c :: l, c, h1, List.isChain_cons_cons.2 ⟨hc, h2⟩, List.isChain_cons_cons.2 ⟨hE, h3⟩, h4, hc, hgE, ?_⟩⟩
    cases l with
    | nil => simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at h1; subst h1; exact Relation.ReflTransGen.refl
    | cons a l => rw [List.getLast?_cons_cons] at h1; exact (I.path_desc P _ _ h2 y (List.mem_of_getLast? h1)).1
  choose yy hyy using hosts
  have yQ : ∀ g, Dl g → I.InQ0 P (yy g) ∧ I.Desc P z (yy g) ∧ yy g ≠ z := by
    intro g hg
    obtain ⟨l, c, h1, h2, _, _, h5, _, h7⟩ := hyy g hg
    have := I.path_desc P _ _ h2 _ (List.mem_of_getLast? h1)
    refine ⟨this.2, this.1, fun e => ?_⟩
    rw [e] at h7; exact I.lemma4_5b P hP z (Relation.TransGen.head' h5 h7)
  have yinj : ∀ g g', Dl g → Dl g' → yy g = yy g' → g = g' := by
    intro g g' hg hg' e
    obtain ⟨_, c, _, _, _, _, h5, h6, h7⟩ := hyy g hg
    obtain ⟨_, c', _, _, _, _, h5', h6', h7'⟩ := hyy g' hg'
    have hcc := I.child_unique P hP z c c' _ h5 h5' h7 (e ▸ h7')
    subst hcc
    by_contra hne
    have ht := I.child_top P z c h5
    have h8 : ({I.tq P c, g, g'} : Finset G) ⊆ I.E P c := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [I.tq_mem P c h5.2.1.1, h6, h6']
    have := card_le_card h8
    rw [I.E_card P c h5.2.1.1, card_insert_of_notMem, card_pair hne] at this
    · omega
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun e => nJ (hY hg.1) (e ▸ ht), fun e => nJ (hY hg'.1) (e ▸ ht)⟩
  -- the first owner map
  have hX0 : ∃ X0 : G → A, (∀ i, ∀ g ∈ P i, X0 g = i) ∧ (∀ g, Dl g → X0 g = yy g) ∧ (∀ g ∈ Y, ¬ Dl g → X0 g = z) ∧
      ∀ g ∈ J P, g ∉ Y → g ∈ hb (X0 g) := by
    refine ⟨fun g => if h : ∃ i, g ∈ P i then h.choose else if Dl g then yy g else if g ∈ Y then z else
      if h : ∃ i, g ∈ hb i then h.choose else z, fun i g hg => ?_, fun g hg => ?_, fun g hg hg' => ?_, fun g hg hg' => ?_⟩
    · have h : ∃ i, g ∈ P i := ⟨i, hg⟩
      simp only [dif_pos h]; exact uh h.choose_spec hg
    · have h : ¬ ∃ i, g ∈ P i := fun ⟨i, hi⟩ => nJ (hY hg.1) hi
      simp only [dif_neg h, if_pos hg]
    · have h : ¬ ∃ i, g ∈ P i := fun ⟨i, hi⟩ => nJ (hY hg) hi
      simp only [dif_neg h, if_neg hg', if_pos hg]
    · have h : ¬ ∃ i, g ∈ P i := fun ⟨i, hi⟩ => nJ hg hi
      have h1 : ¬ Dl g := fun h => hg' h.1
      have h2 := (hcov g hg).resolve_left hg'
      simp only [dif_neg h, if_neg h1, if_neg hg', dif_pos h2]; exact h2.choose_spec
  obtain ⟨X0, x1, x2, x3, x4⟩ := hX0
  have inP : ∀ g, g ∈ J P ∨ ∃ i, g ∈ P i := fun g => by
    by_cases h : ∃ i, g ∈ P i
    · exact Or.inr h
    · push Not at h; exact Or.inl ((mem_J P g).2 h)
  -- what the hosts have
  have fz : ∀ g, X0 g = z → g ∈ P z ∨ (g ∈ Y ∧ ¬ Dl g) := by
    intro g hg
    rcases inP g with hJ | ⟨i, hi⟩
    · by_cases hgY : g ∈ Y
      · refine Or.inr ⟨hgY, fun h => (yQ g h).2.2 ((x2 g h).symm.trans hg)⟩
      · have := x4 g hJ hgY; rw [hg, hz z hzv] at this; simp at this
    · rw [x1 i g hi] at hg; exact Or.inl (hg ▸ hi)
  have fy : ∀ g, Dl g → ∀ g', X0 g' = yy g → g' ∈ P (yy g) ∨ g' = g := by
    intro g hg g' hg'
    rcases inP g' with hJ | ⟨i, hi⟩
    · by_cases hgY : g' ∈ Y
      · by_cases hD : Dl g'
        · exact Or.inr (yinj g' g hD hg ((x2 g' hD).symm.trans hg'))
        · exact absurd (hg'.symm.trans (x3 g' hgY hD)) (yQ g hg).2.2
      · have := x4 g' hJ hgY; rw [hg', hz _ (hzv.trans (yQ g hg).2.1)] at this; simp at this
    · rw [x1 i g' hi] at hg'; exact Or.inl (hg' ▸ hi)
  -- shielding
  let bun : A → Finset G := fun i => univ.filter fun g => X0 g = i
  have mb : ∀ i g, g ∈ bun i ↔ X0 g = i := fun i g => by simp [bun]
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
  have XP : ∀ i, ∀ g ∈ P i, X g = i := by
    intro i g hg
    have h : ¬ ∃ x, w x = some g := fun ⟨x, hx⟩ => nJ (hY (w1 x g hx).2.1) hg
    simp only [X, dif_neg h]; exact x1 i g hg
  have wN : ∀ i, i ∉ N → ∀ g, X g = i → X0 g = i ∧ ∀ x, w x ≠ some g := fun i hi g hg =>
    (X1 g i hg).resolve_left fun h => hi (w1 i g h).1
  have nned : ∀ i, I.Free P i → ∀ g, g ∈ P i ∨ g ∈ J P → ¬ I.Needed P g := fun i hi g hg =>
    I.not_needed P hP.valid i hi g (mem_union.2 hg)
  -- a member of N whose K lies in the bundle of a host has taken a good of that bundle
  have shield : ∀ x g, Take x g → ∃ g', w x = some g' ∧ X0 g' = X0 g ∧ (X0 g = z → g' ∈ I.K x) ∧ g' ∈ Y := by
    intro x g h
    obtain ⟨g', hg'⟩ := w2 x ⟨g, h⟩
    have h' := w1 x g' hg'
    obtain ⟨k, hk⟩ := card_pos.1 (by rw [I.K_card x (hN x h.1).1.1.1]; omega : 0 < (I.K x).card)
    have e : X0 g' = X0 g := ((mb _ _).1 (h'.2.2.1.1 hk)).symm.trans ((mb _ _).1 (h.2.2.1.1 hk))
    exact ⟨g', hg', e, fun hz => h'.2.2.2 (e.trans hz), h'.2.1⟩
  refine hns ⟨X, XP, fun g hg => ?_, ?_⟩
  · -- the goods of J go to free agents
    rcases X1 g _ rfl with h | ⟨h, _⟩
    · exact (hN _ (w1 _ g h).1).1.2.1
    · rw [← h]
      by_cases hgY : g ∈ Y
      · by_cases hD : Dl g
        · rw [x2 g hD]; exact (I.lemma4_4a P hP _ (yQ g hD).1.1).1
        · rw [x3 g hgY hD]; exact hzf
      · exact hfr _ (ne_empty_of_mem (x4 g hg hgY))
  intro i j T hij hE hss
  set B := univ.filter fun g => X g = i with hBdef
  have mB : ∀ g, g ∈ B ↔ X g = i := fun g => by simp [hBdef]
  have two : (∀ g ∈ B, ¬ I.Needed P g) → ∀ x T, I.IsEdge x (P x) T → T ⊂ B → 2 ≤ T.card := by
    intro hn x T hE hss
    by_contra hc
    have h0 := card_pos.2 (I.edge_nonempty x _ T hE)
    obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
    exact hn g (hss.1 (mem_singleton_self g)) ⟨x, hE⟩
  by_cases hiz : i = z
  · -- the bundle of `z`
    subst hiz
    have hB : ∀ g ∈ B, X0 g = z ∧ (∀ x, w x ≠ some g) ∧ (g ∈ P z ∨ (g ∈ Y ∧ ¬ Dl g)) := fun g hg => by
      have := wN z hzN g ((mB g).1 hg); exact ⟨this.1, this.2, fz g this.1⟩
    have hn : ∀ g ∈ B, ¬ I.Needed P g := fun g hg => nned z hzf g ((hB g hg).2.2.imp id fun h => hY h.1)
    have hbB : B ⊆ bun z := fun g hg => (mb z g).2 (hB g hg).1
    have hne : (univ.filter fun T : Finset G => T ⊂ B ∧ ∃ x, x ≠ z ∧ I.IsEdge x (P x) T).Nonempty :=
      ⟨T, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hss, j, hij.symm, hE⟩⟩
    obtain ⟨T₀, hT₀, hmin⟩ := exists_min_image _ card hne
    simp only [mem_filter, mem_univ, true_and] at hT₀ hmin
    obtain ⟨hTB, x, hxz, hxE⟩ := hT₀
    have hT2 := two hn x T₀ hxE hTB
    have inY : ∀ g ∈ T₀, g ∉ P z → g ∈ Y ∧ ¬ Dl g := fun g hg h => (hB g (hTB.1 hg)).2.2.resolve_left h
    by_cases hsoft : I.Soft P x ∧ T₀ = I.K x
    · obtain ⟨hs, rfl⟩ := hsoft
      have hxv : x ≠ v := by
        rintro rfl; exact hxz (I.cend_one P hP _ (by rw [hs.2.2]; simp)).symm
      have hNx : x ∈ N → I.K x ⊆ P z := by
        intro hxN g hg
        by_contra hgz
        have hgY := inY g hg hgz
        have hg0 := (hB g (hTB.1 hg)).1
        have hT : Take x g := ⟨hxN, hgY.1, by rw [hg0]; exact lt_of_lt_of_le hTB hbB, fun _ => hg⟩
        obtain ⟨g', h1, _, h3, _⟩ := shield x g hT
        exact (hB g' (hTB.1 (h3 hg0))).2.1 x h1
      by_cases hm : (I.K x ∩ P z).Nonempty
      · have hl : I.IsLanding P v ⟨x, I.K x, [], I.K x \ P z⟩ :=
          ⟨hs, hxv, rfl, Or.inl ⟨rfl, hm, fun g hg => hY (inY g (mem_sdiff.1 hg).1 (mem_sdiff.1 hg).2).1, rfl⟩⟩
        have := hnl _ hl fun g hg => (inY g (mem_sdiff.1 hg).1 (mem_sdiff.1 hg).2).1
        refine this.2 ⟨rfl, ?_⟩
        exact eq_of_subset_of_card_le (hNx this.1) (by rw [I.K_card x hs.1.1]; exact hzc)
      · have hd : ∀ g ∈ I.K x, g ∉ P z := fun g hg h => hm ⟨g, mem_inter.2 ⟨hg, h⟩⟩
        refine hnk x hs (fun hxN => ?_) hxv fun g hg => (inY g hg (hd g hg)).1
        obtain ⟨k, hk⟩ := I.edge_nonempty _ _ _ hxE
        exact hd k hk (hNx hxN hk)
    · have hsub : T₀ ⊆ P z ∪ J P := fun g hg => mem_union.2 (((hB g (hTB.1 hg)).2.2).imp id fun h => hY h.1)
      by_cases hxQ : I.InQ0 P x
      · have hTE : T₀ = I.E P x := (I.tab_edge _ _ _ hxQ.1).1 hxE
        have hhost : I.InS P z ∨ I.InQ P z ∨ I.InU P z := by
          rcases I.cend_eq_or P hP v with e | e
          · rw [hzdef, e]; exact hv.elim Or.inl fun h => Or.inr (Or.inr h)
          · exact Or.inr (Or.inl e.1)
        have hch := I.lemma4_5a P hP x z hxQ hhost hxz (hTE ▸ hsub)
        have h1 := I.no_chain_child P hP v x hch
        have : ¬ T₀ ⊆ P z := fun h => h1 (hTE ▸ eq_of_subset_of_card_le h (by rw [hTE, I.E_card P x hxQ.1]; exact hzc))
        obtain ⟨g, hg, hgz⟩ := not_subset.1 this
        have := inY g hg hgz
        exact this.2 ⟨this.1, x, hch, hTE ▸ hg⟩
      · refine hno ⟨x, T₀, [], T₀ ∩ J P⟩ ⟨hxQ, rfl, Or.inl ⟨rfl, hxz, ⟨hxE, hsoft⟩, hsub, fun y T' hy hE' hss' => ?_⟩⟩ fun g hg => ?_
        · have := hmin T' ⟨hss'.trans hTB, y, hy, hE'⟩
          have h5 : T'.card < T₀.card := card_lt_card hss'
          omega
        · have := mem_inter.1 hg; exact (inY g this.1 (nJ this.2)).1
  by_cases hiy : ∃ g, Dl g ∧ i = yy g
  · -- the bundle of a host `y_g`
    obtain ⟨g, hg, rfl⟩ := hiy
    obtain ⟨hyQ, hyd, hyz⟩ := yQ g hg
    obtain ⟨l, c, h1, h2, h3, h4, _⟩ := hyy g hg
    have hgJ := hY hg.1
    have hyN : yy g ∉ N := fun h => softQ (hN _ h).1 hyQ.1
    have hB : ∀ g' ∈ B, (∀ x, w x ≠ some g') ∧ X0 g' = yy g ∧ (g' ∈ P (yy g) ∨ g' = g) := fun g' hg' => by
      have := wN _ hyN g' ((mB g').1 hg'); exact ⟨this.2, this.1, fy g hg g' this.1⟩
    have hyf := (I.lemma4_4a P hP _ hyQ.1).1
    have hn : ∀ g' ∈ B, ¬ I.Needed P g' := fun g' hg' => nned _ hyf g' ((hB g' hg').2.2.imp id fun h => by rw [h]; exact hgJ)
    have hT2 := two hn j T hE hss
    have hBs : B ⊆ insert g (P (yy g)) := fun g' hg' => by
      rcases (hB g' hg').2.2 with h | h
      · exact mem_insert_of_mem h
      · rw [h]; exact mem_insert_self _ _
    have hcB := card_le_card hBs
    rw [card_insert_of_notMem (nJ hgJ), I.inQ_card P _ hyQ.1] at hcB
    have hcT := card_lt_card hss
    have hBe : B = insert g (P (yy g)) := eq_of_subset_of_card_le hBs (by
      rw [card_insert_of_notMem (nJ hgJ), I.inQ_card P _ hyQ.1]; omega)
    have hgB : g ∈ B := by rw [hBe]; exact mem_insert_self _ _
    have hTs : ∀ g' ∈ T, g' ∈ P (yy g) ∨ g' = g := fun g' h => (hB g' (hss.1 h)).2.2
    have hcase : T = P (yy g) ∨ ∃ h ∈ P (yy g), T = {h, g} := by
      by_cases hgT : g ∈ T
      · right
        obtain ⟨h, hh⟩ : ∃ h, T.erase g = {h} := card_eq_one.1 (by rw [card_erase_of_mem hgT]; omega)
        have hh' : h ∈ T.erase g := by rw [hh]; exact mem_singleton_self h
        refine ⟨h, (hTs h (mem_of_mem_erase hh')).resolve_right (ne_of_mem_erase hh'), ?_⟩
        rw [← insert_erase hgT, hh, pair_comm]
      · left
        exact eq_of_subset_of_card_le (fun g' h => (hTs g' h).resolve_right fun e => hgT (e ▸ h)) (by rw [I.inQ_card P _ hyQ.1]; exact hT2)
    by_cases hsoft : I.Soft P j ∧ T = I.K j
    · obtain ⟨hs, rfl⟩ := hsoft
      by_cases hjN : j ∈ N
      · have hT : Take j g := ⟨hjN, hg.1, by
          rw [x2 g hg]; exact lt_of_lt_of_le hss fun g' hg' => (mb _ g').2 (hB g' hg').2.1,
          fun e => absurd ((x2 g hg).symm.trans e) hyz⟩
        obtain ⟨g', h1, h2, _, h5⟩ := shield j g hT
        rw [x2 g hg] at h2
        have := (fy g hg g' h2).resolve_left (nJ (hY h5))
        exact (hB g hgB).1 j (this ▸ h1)
      by_cases hjv : j = v
      · -- `v` takes its own K
        subst hjv
        have hd : ∃ f, I.Deliver P j f (I.K j) {g} := by
          rcases hcase with e | ⟨h, hh, e⟩ <;> rw [e]
          · obtain ⟨f, h1', h2', _⟩ := I.deliver_cend P hP j hv
            exact I.deliver_path P hP j hv g hgJ l _ hzv
              ⟨f, I.deliver_cost P j f _ _ {g} h1' (singleton_subset_iff.2 hgJ) subset_union_left, h2'⟩ h2 h3 _ h1
          · exact I.deliver_pair P hP j hv l h2 _ h1 h g hh hgJ
        obtain ⟨f, hf⟩ := hd
        obtain ⟨h, hh, hhK⟩ : ∃ h ∈ P (yy g), h ∈ I.K j := by
          rcases hcase with e | ⟨h, hh, e⟩
          · obtain ⟨k, hk⟩ := I.edge_nonempty _ _ _ hE; exact ⟨k, e ▸ hk, hk⟩
          · exact ⟨h, hh, by rw [e]; exact mem_insert_self _ _⟩
        exact I.self_land P hP j hs f {g} hf (yy g) h hij (hzv.trans hyd) hh hhK
      · have hl : I.IsLanding P v ⟨j, I.K j, l, {g}⟩ := by
          refine ⟨hs, hjv, rfl, Or.inr ⟨yy g, h1, h2, ?_⟩⟩
          rcases hcase with e | ⟨h, hh, e⟩
          · exact Or.inr ⟨e, g, hgJ, rfl, h3⟩
          · exact Or.inl ⟨h, hh, g, hgJ, e, rfl⟩
        exact hjN (hnl _ hl (singleton_subset_iff.2 hg.1)).1
    · by_cases hjQ : I.InQ0 P j
      · have hTE : T = I.E P j := (I.tab_edge _ _ _ hjQ.1).1 hE
        refine h4 j (I.lemma4_5a P hP j _ hjQ (Or.inr (Or.inl hyQ.1)) hij.symm fun g' hg' => ?_) fun g' hg' => ?_
        · exact mem_union.2 ((hTs g' (hTE ▸ hg')).imp id fun h => by rw [h]; exact hgJ)
        · exact mem_union.2 ((hTs g' (hTE ▸ hg')).imp id mem_singleton.2)
      · rcases hcase with e | ⟨h, hh, e⟩
        · refine hyQ.2 ?_
          by_cases hQ : I.InQ P j
          · have hH : I.InH P j := by by_contra h; exact hjQ ⟨hQ, h⟩
            exact .step _ j hyQ.1 hH (e.symm.trans ((I.tab_edge _ _ _ hQ).1 hE))
          · exact .base _ j hyQ.1 hQ ⟨e ▸ hE, fun h => hsoft ⟨h.1, e.trans h.2⟩⟩
        · refine hno ⟨j, T, l, T ∩ J P⟩ ⟨hjQ, rfl, Or.inr ⟨yy g, h1, h2, hij.symm, ⟨hE, hsoft⟩, h, hh, g, hgJ, e⟩⟩ fun g' hg' => ?_
          have := mem_inter.1 hg'
          rw [((hTs g' this.1).resolve_left (nJ this.2))]; exact hg.1
  -- the other agents
  have hoth : ∀ g, X0 g = i → g ∈ P i ∨ g ∈ hb i := by
    intro g hg
    rcases inP g with hJ | ⟨k, hk⟩
    · by_cases hgY : g ∈ Y
      · by_cases hD : Dl g
        · exact absurd ⟨g, hD, hg.symm.trans (x2 g hD)⟩ hiy
        · exact absurd (hg.symm.trans (x3 g hgY hD)) hiz
      · exact Or.inr (hg ▸ x4 g hJ hgY)
    · rw [x1 k g hk] at hg; exact Or.inl (hg ▸ hk)
  by_cases hiN : i ∈ N
  · obtain ⟨hs, _, hb0⟩ := hN i hiN
    have hB : ∀ g ∈ B, g ∈ P i ∨ w i = some g := fun g hg => by
      rcases X1 g i ((mB g).1 hg) with h | ⟨h, _⟩
      · exact Or.inr h
      · rcases hoth g h with h | h
        · exact Or.inl h
        · rw [hb0] at h; simp at h
    have hn : ∀ g ∈ B, ¬ I.Needed P g := fun g hg => nned i hs.2.1 g ((hB g hg).imp id fun h => hY (w1 i g h).2.1)
    refine I.small_ok P B ?_ hn j T hE hss
    cases hwi : w i with
    | none =>
      have : B ⊆ P i := fun g hg => (hB g hg).resolve_right (by rw [hwi]; simp)
      have := card_le_card this; rw [hs.2.2, card_singleton] at this; omega
    | some g0 =>
      have : B ⊆ insert g0 (P i) := fun g hg => by
        rcases hB g hg with h | h
        · exact mem_insert_of_mem h
        · rw [hwi] at h; rw [Option.some.inj h]; exact mem_insert_self _ _
      have := card_le_card this
      have h2 := card_insert_le g0 (P i)
      rw [hs.2.2, card_singleton] at h2; rw [hs.2.2] at this; omega
  · exact hok i j T hij hE (lt_of_lt_of_le hss fun g hg => mem_union.2 (hoth g (wN i hiN g ((mB g).1 hg)).1))

/-- **Lemma 6.3** as in the text, for `v ∈ U` -/
theorem lemma6_3 (P : State A G) (hP : I.Max2 P) (hns : ¬ I.HasSplit P) (v : A) (hv : I.InU P v) (Y : Finset G)
    (hb : A → Finset G) (hY : Y ⊆ J P) (hcov : ∀ g ∈ J P, g ∈ Y ∨ ∃ i, g ∈ hb i) (hz : ∀ i, I.Desc P v i → hb i = ∅)
    (hfr : ∀ i, hb i ≠ ∅ → I.Free P i)
    (hok : ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P i ∪ hb i) (N : Finset A) (hN : ∀ j ∈ N, I.Soft P j ∧ j ≠ v ∧ hb j = ∅) :
    (∃ α, I.IsOption P v α ∧ α.D ⊆ Y) ∨
    (∃ α, I.IsLanding P v α ∧ α.D ⊆ Y ∧ (α.x ∉ N ∨ I.IsIII P v α)) ∨
    (∃ j, I.Soft P j ∧ j ∉ N ∧ j ≠ v ∧ I.K j ⊆ Y) :=
  I.lemma6_3' P hP hns v (Or.inr hv) Y hb hY hcov hz hfr hok N hN

end Core
end EFX.K4
