import Lean4k.Exchanges.Pairs
/-! # Arcs: the definition, and how an arc is carried out -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- one step on a `g`-path -/
def GStep (P : State A G) (g : G) (p q : A) : Prop := I.InQ P q ∧ I.E P q ⊆ P p ∪ {g}
/-- there is a `g`-path that starts at a child of `e` and ends in `q` -/
def GPath (P : State A G) (g : G) (e q : A) : Prop := Relation.TransGen (I.GStep P g) e q

/-- a root arc of `m` with the edge `T` and the cost `D` -/
def RootArc (P : State A G) (m x : A) (T D : Finset G) : Prop := I.Claim P (I.cend P m) x T ∧ D = T ∩ J P
/-- a path arc of `m` -/
def PathArc (P : State A G) (m x : A) (T D : Finset G) : Prop :=
  ∃ g ∈ J P, ∃ q, I.GPath P g (I.cend P m) q ∧ I.IsEdge x (P x) T ∧ (T = P q ∨ ∃ h ∈ P q, T = {h, g}) ∧ D = {g}

end Core

/-- the exit, the edge and the cost of an arc -/
@[ext] structure Arc (A G : Type) where
  x : A
  T : Finset G
  D : Finset G

namespace Core
variable (I : Core A G)

/-- **arcs** of `m` -/
def IsArc (P : State A G) (m : A) (α : Arc A G) : Prop :=
  α.x ≠ m ∧ ¬ I.InQ P α.x ∧ (I.RootArc P m α.x α.T α.D ∨ I.PathArc P m α.x α.T α.D)

/-- inside the zone of `m`, the agents `y` with `f y = some B` get the new bases `B`, `m` gives its whole base away, and the goods `W` become
available, at the cost `D ⊆ J` -/
structure Give (P : State A G) (m : A) (f : A → Option (Finset G)) (W D : Finset G) : Prop where
  dJ : D ⊆ J P
  dom : ∀ y B, f y = some B → I.Desc P m y ∧ y ≠ m ∧ (B = I.E P y ∨ ∃ k ∈ P y, B = {I.tq P y, k})
  sub : ∀ y B, f y = some B → B ⊆ I.zone P m ∪ D
  wsub : W ⊆ I.zone P m ∪ D
  fresh : ∀ x g, g ∈ P x → x ≠ m → f x = none → g ∉ W ∧ ∀ y B, f y = some B → g ∉ B
  disj : ∀ y y' B B', y ≠ y' → f y = some B → f y' = some B' → Disjoint B B'
  wdisj : ∀ y B, f y = some B → Disjoint B W
  rise : (∃ c, f c ≠ none) → ∃ c B, f c = some B ∧ I.phi c (P c) < I.phi c B

/-- nothing happens: the whole base of `y` is available -/
theorem give_nil (P : State A G) (hP : I.Maximal P) (y : A) : I.Give P y (fun _ => none) (P y) ∅ where
  dJ := empty_subset _
  dom := by simp
  sub := by simp
  wsub := fun g hg => mem_union_left _ ((I.mem_zone P y g).2 ⟨y, Relation.ReflTransGen.refl, hg⟩)
  fresh := fun x g hg hx _ => ⟨fun h => hx (I.unique_holder P hP.valid.toIsState hg h), by simp⟩
  disj := by simp
  wdisj := by simp
  rise := by simp

/-- one step: `z` gets `B` from the goods that are available and its own base, and the part `W'` of its base becomes available -/
theorem give_step (P : State A G) (hP : I.Maximal P) (y z : A) (f : A → Option (Finset G)) (W W' B D : Finset G) (h : I.Give P y f W D)
    (hf : f z = none) (hz : I.Desc P y z) (hne : z ≠ y) (hB : B = I.E P z ∨ ∃ k ∈ P z, B = {I.tq P z, k})
    (hr : (∃ c, f c ≠ none) ∨ I.phi z (P z) < I.phi z B)
    (hsub : B ⊆ W ∪ P z) (hW : W' ⊆ P z) (hd : Disjoint B W') : I.Give P y (Function.update f z (some B)) W' D := by
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  have hzo : ∀ g ∈ P z, g ∈ I.zone P y := fun g hg => (I.mem_zone P y g).2 ⟨z, hz, hg⟩
  have hdB : ∀ m B', f m = some B' → Disjoint B B' := fun m B' hm => disjoint_left.2 fun g hg hg' => by
    rcases mem_union.1 (hsub hg) with h1 | h1
    · exact disjoint_left.1 (h.wdisj m B' hm) hg' h1
    · exact (h.fresh z g h1 hne hf).2 m B' hm hg'
  have up : ∀ m B', Function.update f z (some B) m = some B' → (m = z ∧ B' = B) ∨ (m ≠ z ∧ f m = some B') := by
    intro m B' hm
    by_cases e : m = z
    · subst e; rw [Function.update_self] at hm; exact Or.inl ⟨rfl, (Option.some.inj hm).symm⟩
    · rw [Function.update_of_ne e] at hm; exact Or.inr ⟨e, hm⟩
  refine ⟨h.dJ, ?_, ?_, fun g hg => mem_union_left _ (hzo g (hW hg)), ?_, ?_, ?_, fun _ => ?_⟩
  · intro m B' hm
    rcases up m B' hm with ⟨rfl, rfl⟩ | ⟨_, hm⟩
    · exact ⟨hz, hne, hB⟩
    · exact h.dom m B' hm
  · intro m B' hm
    rcases up m B' hm with ⟨rfl, rfl⟩ | ⟨_, hm⟩
    · intro g hg
      rcases mem_union.1 (hsub hg) with h1 | h1
      · exact h.wsub h1
      · exact mem_union_left _ (hzo g h1)
    · exact h.sub m B' hm
  · intro x g hg hx hfx
    have hxz : x ≠ z := by rintro rfl; rw [Function.update_self] at hfx; cases hfx
    rw [Function.update_of_ne hxz] at hfx
    refine ⟨fun hg' => hxz (uh hg (hW hg')), fun m B' hm hg' => ?_⟩
    rcases up m B' hm with ⟨rfl, rfl⟩ | ⟨_, hm⟩
    · rcases mem_union.1 (hsub hg') with h1 | h1
      · exact (h.fresh x g hg hx hfx).1 h1
      · exact hxz (uh hg h1)
    · exact (h.fresh x g hg hx hfx).2 m B' hm hg'
  · intro m m' B1 B2 hmm h1 h2
    rcases up m B1 h1 with ⟨rfl, rfl⟩ | ⟨_, e1⟩ <;> rcases up m' B2 h2 with ⟨rfl, rfl⟩ | ⟨_, e2⟩
    · exact absurd rfl hmm
    · exact hdB m' B2 e2
    · exact (hdB m B1 e1).symm
    · exact h.disj m m' B1 B2 hmm e1 e2
  · intro m B' hm
    rcases up m B' hm with ⟨rfl, rfl⟩ | ⟨_, hm⟩
    · exact hd
    · exact disjoint_left.2 fun g hg hg' => (h.fresh z g (hW hg') hne hf).2 m B' hm hg

  · rcases hr with hr | hr
    · obtain ⟨c, B', h1, h2⟩ := h.rise hr
      exact ⟨c, B', by rw [Function.update_of_ne (fun e => by rw [e, hf] at h1; cases h1)]; exact h1, h2⟩
    · exact ⟨z, B, Function.update_self .., hr⟩

/-- goods of `J` can be added -/
theorem give_cost (P : State A G) (y : A) (f : A → Option (Finset G)) (W W' D : Finset G) (h : I.Give P y f W ∅)
    (hD : D ⊆ J P) (hW : W' ⊆ W ∪ D) : I.Give P y f W' D where
  dJ := hD
  dom := h.dom
  sub := fun m B hm g hg => mem_union_left _ ((mem_union.1 (h.sub m B hm hg)).resolve_right (notMem_empty g))
  wsub := fun g hg => by
    rcases mem_union.1 (hW hg) with h1 | h1
    · exact mem_union_left _ ((mem_union.1 (h.wsub h1)).resolve_right (notMem_empty g))
    · exact mem_union_right _ h1
  fresh := fun x g hg hx hfx => ⟨fun h' => by
    rcases mem_union.1 (hW h') with h1 | h1
    · exact (h.fresh x g hg hx hfx).1 h1
    · exact (mem_J P g).1 (hD h1) x hg, (h.fresh x g hg hx hfx).2⟩
  disj := h.disj
  wdisj := fun m B hm => disjoint_left.2 fun g hg hg' => by
    rcases mem_union.1 (hW hg') with h1 | h1
    · exact disjoint_left.1 (h.wdisj m B hm) hg h1
    · exact disjoint_left.1 (I.zone_disj_J P y) ((mem_union.1 (h.sub m B hm hg)).resolve_right (notMem_empty g)) (hD h1)
  rise := h.rise

section
variable {I} {P : State A G} (hP : I.Maximal P) {m : A} (hm : I.Host P m)
include hP hm

/-- a child of an agent below which nothing has happened -/
theorem child_fresh (p z : A) (f : A → Option (Finset G)) (hc : I.Child P p z) (hf : ∀ y, f y ≠ none → I.Desc P y p) : f z = none := by
  by_contra h
  exact I.no_child_cycle P hP z (Relation.TransGen.tail' (hf z h) hc)

theorem edge_rise (q : A) (hq : I.InQ P q) : I.phi q (P q) < I.phi q (I.E P q) :=
  I.P2 q _ _ (hP.adm q) ((I.tab_edge q _ _ hq).2 rfl) fun h => by have := I.inQ_card P q hq; rw [h.2.1] at this; simp at this

/-- the whole base of `e(m)` -/
theorem give_chain : ∃ f, I.Give P m f (P (I.cend P m)) ∅ ∧ (∀ y, f y ≠ none → I.Desc P y (I.cend P m)) ∧
    (I.cend P m ≠ m → f (I.cend P m) ≠ none) := by
  have h := (chainEnd_cend hP.valid.toIsState hm).1
  generalize I.cend P m = z at h ⊢
  induction h with
  | refl => exact ⟨_, I.give_nil P hP m, by simp, fun h => absurd rfl h⟩
  | @tail p z hp hn ih =>
    obtain ⟨f, hd, hf, _⟩ := ih
    obtain ⟨hq, hE⟩ := I.nextC_some P p z hn
    have hc : I.Child P p z := ⟨hq, hE ▸ subset_union_left⟩
    have hne : z ≠ m := fun e => I.no_child_cycle P hP m (.tail' (I.chain_desc P m p hp) (e ▸ hc))
    refine ⟨_, I.give_step P hP m z f _ (P z) (I.E P z) ∅ hd (child_fresh hP hm p z f hc hf) ((I.chain_desc P m p hp).tail hc) hne
      (Or.inl rfl) (Or.inr (edge_rise hP hm z hq)) (by rw [hE]; exact subset_union_left) (Subset.refl _) sdiff_disjoint, fun y hy => ?_,
      fun _ => by rw [Function.update_self]; simp⟩
    by_cases e : y = z
    · subst e; exact .refl
    · rw [Function.update_of_ne e] at hy; exact (hf y hy).tail hc

theorem gstep_child (g : G) (hg : g ∈ J P) (p q : A) (h : I.GStep P g p q) : I.Child P p q :=
  ⟨h.1, h.2.trans (union_subset_union_right (singleton_subset_iff.2 hg))⟩

theorem gpath_desc (g : G) (hg : g ∈ J P) (p q : A) (h : I.GPath P g p q) : Relation.TransGen (I.Child P) p q :=
  Relation.TransGen.mono (fun p q h => gstep_child hP hm g hg p q h) _ _ h

/-- along a `g`-path to `q` one good of `B_q` can be given at no cost, and the whole base at the cost `{g}` -/
theorem give_gpath (g : G) (hg : g ∈ J P) (q : A) (h : I.GPath P g (I.cend P m) q) :
    (∀ h ∈ P q, ∃ f, I.Give P m f {h} ∅ ∧ (∀ y, f y ≠ none → I.Desc P y q) ∧ ∃ y, f y ≠ none) ∧
    ∃ f, I.Give P m f (P q) {g} ∧ (∀ y, f y ≠ none → I.Desc P y q) ∧ ∃ y, f y ≠ none := by
  -- one step from `p`, if `p` can give the good `t_q`
  have step : ∀ p q, I.Desc P m p → I.GStep P g p q → (∀ h ∈ P p, ∃ f, I.Give P m f {h} ∅ ∧ (∀ y, f y ≠ none → I.Desc P y p) ∧
      ((∃ y, f y ≠ none) ∨ g ∈ I.E P q)) →
      (∀ h ∈ P q, ∃ f, I.Give P m f {h} ∅ ∧ (∀ y, f y ≠ none → I.Desc P y q) ∧ ∃ y, f y ≠ none) ∧
      (g ∈ I.E P q → ∃ f, I.Give P m f (P q) {g} ∧ (∀ y, f y ≠ none → I.Desc P y q) ∧ ∃ y, f y ≠ none) := by
    intro p q hp hs ih
    have hc := gstep_child hP hm g hg p q hs
    have hq := hs.1
    have ht := I.child_top P hP p q hc
    have htq : I.tq P q ∉ P q := (mem_sdiff.1 (I.tq_mem P q hq)).2
    have hne : q ≠ m := fun e => I.no_child_cycle P hP m (.tail' hp (e ▸ hc))
    obtain ⟨f, hd, hf, hr⟩ := ih _ ht
    have hfq := child_fresh hP hm p q f hc hf
    have below : ∀ B, (∀ y, Function.update f q (some B) y ≠ none → I.Desc P y q) ∧ ∃ y, Function.update f q (some B) y ≠ none :=
      fun B => ⟨fun y hy => by
        by_cases e : y = q
        · subst e; exact .refl
        · rw [Function.update_of_ne e] at hy; exact (hf y hy).tail hc, q, by rw [Function.update_self]; simp⟩
    refine ⟨fun h hh => ?_, fun hgE => ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, (P q).erase h = {k} := card_eq_one.1 (by rw [card_erase_of_mem hh, I.inQ_card P q hq])
      have hk' : k ∈ (P q).erase h := by rw [hk]; exact mem_singleton_self k
      refine ⟨_, I.give_step P hP m q f _ {h} {I.tq P q, k} ∅ hd hfq (hp.tail hc) hne (Or.inr ⟨k, mem_of_mem_erase hk', rfl⟩)
        (hr.imp id fun hgE => (I.pair_adm q _ hq k (mem_of_mem_erase hk')).2.2 fun hL =>
          disjoint_left.1 ((I.pair_J P hP q hq).2.2.2 hL) hgE hg) ?_ (singleton_subset_iff.2 hh) ?_, below _⟩
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact mem_union_left _ (mem_singleton_self _)
        · rw [mem_singleton.1 hx]; exact mem_union_right _ (mem_of_mem_erase hk')
      · rw [disjoint_singleton_right]
        intro hx
        rcases mem_insert.1 hx with e | hx
        · exact htq (e ▸ hh)
        · exact ne_of_mem_erase hk' (mem_singleton.1 hx).symm
    · have hgt : I.tq P q ≠ g := fun e => (mem_J P g).1 hg p (e ▸ ht)
      have hW : I.E P q ⊆ {I.tq P q} ∪ {g} := by
        refine (eq_of_subset_of_card_le (s := {I.tq P q} ∪ {g}) (t := I.E P q) (fun x hx => ?_) ?_).ge
        · rcases mem_union.1 hx with hx | hx <;> rw [mem_singleton.1 hx]
          exacts [I.tq_mem P q hq, hgE]
        · rw [I.E_card P q hq, card_union_of_disjoint (disjoint_singleton.2 hgt)]; simp
      exact ⟨_, I.give_step P hP m q f _ (P q) (I.E P q) {g}
        (I.give_cost P m f _ ({I.tq P q} ∪ {g}) {g} hd (singleton_subset_iff.2 hg) (Subset.refl _)) hfq (hp.tail hc) hne
        (Or.inl rfl) (Or.inr (edge_rise hP hm q hq)) (hW.trans subset_union_left) (Subset.refl _) sdiff_disjoint, below _⟩
  have he := I.desc_cend P hP.valid.toIsState m hm
  induction h with
  | @single q hs =>
    have hgE : g ∈ I.E P q := by
      by_contra hn
      refine cend_last hP.valid.toIsState hm q hs.1 (eq_of_subset_of_card_le (fun x hx => ?_) ?_)
      · exact (mem_union.1 (hs.2 hx)).resolve_right fun h' => hn (mem_singleton.1 h' ▸ hx)
      · rw [I.E_card P q hs.1]; exact (cend_card hP.valid.toIsState hm).2
    have := step _ q he hs fun h hh => by
      obtain ⟨f, h1, h2, _⟩ := give_chain hP hm
      exact ⟨f, I.give_cost P m f _ _ ∅ h1 (empty_subset _) ((singleton_subset_iff.2 hh).trans subset_union_left), h2, Or.inr hgE⟩
    exact ⟨this.1, this.2 hgE⟩
  | @tail p q hp hs ih =>
    have hd : I.Desc P m p := he.trans (gpath_desc hP hm g hg _ _ hp).to_reflTransGen
    have := step p q hd hs fun h hh => by
      obtain ⟨f, h1, h2, h3⟩ := ih.1 h hh; exact ⟨f, h1, h2, Or.inl h3⟩
    refine ⟨this.1, ?_⟩
    by_cases hgE : g ∈ I.E P q
    · exact this.2 hgE
    obtain ⟨f, h1, h2, h3⟩ := ih.2
    have hc := gstep_child hP hm g hg p q hs
    refine ⟨_, I.give_step P hP m q f _ (P q) (I.E P q) {g} h1 (child_fresh hP hm p q f hc h2) (hd.tail hc)
      (fun e => I.no_child_cycle P hP m (.tail' hd (e ▸ hc))) (Or.inl rfl) (Or.inl h3) (fun x hx => ?_) (Subset.refl _) sdiff_disjoint, fun y hy => ?_,
      q, by rw [Function.update_self]; simp⟩
    · refine mem_union_left _ ((mem_union.1 (hs.2 hx)).resolve_right fun h' => hgE (mem_singleton.1 h' ▸ hx))
    · by_cases e : y = q
      · subst e; exact .refl
      · rw [Function.update_of_ne e] at hy; exact (h2 y hy).tail hc

/-- **giving**, for a path arc. The exit does not matter, so this is used for `x = m` too. -/
theorem give_path {g : G} (hg : g ∈ J P) {q : A} (h : I.GPath P g (I.cend P m) q) {T : Finset G}
    (hT : T = P q ∨ ∃ h ∈ P q, T = {h, g}) :
    (∃ f, I.Give P m f T {g} ∧ ∃ y, f y ≠ none) ∧ ∀ h ∈ T \ {g}, ∃ f, I.Give P m f {h} ∅ ∧ ∃ y, f y ≠ none := by
  have h1 := give_gpath hP hm g hg q h
  refine ⟨?_, fun k hk => ?_⟩
  · rcases hT with rfl | ⟨k, hk, rfl⟩
    · obtain ⟨f, h2, _, h3⟩ := h1.2; exact ⟨f, h2, h3⟩
    · obtain ⟨f, h2, _, h3⟩ := h1.1 k hk
      exact ⟨f, I.give_cost P m f _ _ {g} h2 (singleton_subset_iff.2 hg) (Subset.refl _), h3⟩
  · have hkq : k ∈ P q := by
      rw [mem_sdiff, mem_singleton] at hk
      rcases hT with rfl | ⟨k', hk', rfl⟩
      · exact hk.1
      · rw [mem_insert, mem_singleton] at hk; exact (hk.1.resolve_right hk.2) ▸ hk'
    obtain ⟨f, h2, _, h3⟩ := h1.1 k hkq; exact ⟨f, h2, h3⟩

/-- **giving**: an arc can be carried out in full, and cheaply for every good `h ∈ T ∖ D` -/
theorem give_arc (α : Arc A G) (h : I.IsArc P m α) :
    (∃ f, I.Give P m f α.T α.D ∧ (I.RootArc P m α.x α.T α.D → I.cend P m ≠ m → f (I.cend P m) ≠ none) ∧
      (¬ I.RootArc P m α.x α.T α.D → ∃ y, f y ≠ none)) ∧ ∀ h ∈ α.T \ α.D, ∃ f, I.Give P m f {h} ∅ := by
  by_cases hr : I.RootArc P m α.x α.T α.D
  · obtain ⟨f, h1, _, h2⟩ := give_chain hP hm
    refine ⟨⟨f, I.give_cost P m f _ _ _ h1 (by rw [hr.2]; exact inter_subset_right) fun g hg => ?_, fun _ => h2, fun h => absurd hr h⟩,
      fun k hk => ⟨f, I.give_cost P m f _ _ ∅ h1 (empty_subset _) (singleton_subset_iff.2 (mem_union_left _ ?_))⟩⟩
    · rcases mem_union.1 (hr.1.2.2.1 hg) with h' | h'
      · exact mem_union_left _ h'
      · exact mem_union_right _ (by rw [hr.2]; exact mem_inter.2 ⟨hg, h'⟩)
    · rw [mem_sdiff, hr.2, mem_inter, not_and] at hk
      exact (mem_union.1 (hr.1.2.2.1 hk.1)).resolve_right (hk.2 hk.1)
  · obtain ⟨g, hg, q, hq, _, hT, hD⟩ := h.2.2.resolve_left hr
    have := give_path hP hm hg hq hT
    rw [hD]
    exact ⟨this.1.imp fun f h => ⟨h.1, fun h => absurd h (by rw [← hD]; exact hr), fun _ => h.2⟩, fun k hk => (this.2 k hk).imp fun f h => h.1⟩
end

end Core
end EFX.K4
