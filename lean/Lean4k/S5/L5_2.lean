import Lean4k.Exch
import Lean4k.S4.L4_6
import Lean4k.S5.L5_3
/-! # 5.2: options and landings can be carried out -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- nothing happens: the whole base of `y` is available -/
theorem deliver_nil (P : State A G) (hP : I.Max2 P) (y : A) : I.Deliver P y (fun _ => none) (P y) ∅ where
  dJ := empty_subset _
  dom := by simp
  sub := by simp
  wsub := fun g hg => mem_union_left _ ((I.mem_zone P y g).2 ⟨y, Relation.ReflTransGen.refl, hg⟩)
  fresh := fun x g hg hx _ => ⟨fun h => hx (I.unique_holder P hP.valid.toIsState hg h), by simp⟩
  disj := by simp
  wdisj := by simp

/-- one step: `z` gets `B` from the goods that are available and its own base, and the part `W'` of its base becomes available -/
theorem deliver_step (P : State A G) (hP : I.Max2 P) (y z : A) (f : A → Option (Finset G)) (W W' B D : Finset G) (h : I.Deliver P y f W D)
    (hf : f z = none) (hz : I.Desc P y z) (hne : z ≠ y) (hB : B = I.E P z ∨ ∃ k ∈ P z, B = {I.tq P z, k})
    (hsub : B ⊆ W ∪ P z) (hW : W' ⊆ P z) (hd : Disjoint B W') : I.Deliver P y (Function.update f z (some B)) W' D := by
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
  refine ⟨h.dJ, ?_, ?_, fun g hg => mem_union_left _ (hzo g (hW hg)), ?_, ?_, ?_⟩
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

/-- goods of `J` can be added -/
theorem deliver_cost (P : State A G) (y : A) (f : A → Option (Finset G)) (W W' D : Finset G) (h : I.Deliver P y f W ∅)
    (hD : D ⊆ J P) (hW : W' ⊆ W ∪ D) : I.Deliver P y f W' D where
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

/-- a child of an agent below which nothing has happened -/
theorem child_fresh (P : State A G) (hP : I.Max2 P) (p z : A) (f : A → Option (Finset G)) (hc : I.Child P p z)
    (hf : ∀ m, f m ≠ none → I.Desc P m p) : f z = none := by
  by_contra h
  exact I.lemma4_5b P hP z (Relation.TransGen.tail' (hf z h) hc)

/-- one good of any agent of the zone -/
theorem deliver_one (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (z : A) (hz : I.Desc P y z) :
    ∀ h ∈ P z, ∃ f, I.Deliver P y f {h} ∅ ∧ ∀ m, f m ≠ none → I.Desc P m z := by
  induction hz with
  | refl =>
    intro h hh
    exact ⟨_, I.deliver_cost P y _ _ {h} ∅ (I.deliver_nil P hP y) (empty_subset _)
      (fun g hg => mem_union_left _ (by rw [mem_singleton.1 hg]; exact hh)), by simp⟩
  | @tail p z hp hc ih =>
    intro h hh
    obtain ⟨f, hd, hf⟩ := ih _ (I.child_top P p z hc)
    have hzQ := hc.2.1.1
    have hne : z ≠ y := fun e => I.host_not_Q0 P y hy (e ▸ hc.2.1)
    obtain ⟨k, hk⟩ : ∃ k, (P z).erase h = {k} := card_eq_one.1 (by rw [card_erase_of_mem hh, I.inQ_card P z hzQ])
    have hk' : k ∈ (P z).erase h := by rw [hk]; exact mem_singleton_self k
    have ht : I.tq P z ∉ P z := (mem_sdiff.1 (I.tq_mem P z hzQ)).2
    refine ⟨_, I.deliver_step P hP y z f _ {h} {I.tq P z, k} ∅ hd (I.child_fresh P hP p z f hc hf) (hp.tail hc) hne
      (Or.inr ⟨k, mem_of_mem_erase hk', rfl⟩) ?_ (singleton_subset_iff.2 hh) ?_, fun m hm => ?_⟩
    · intro g hg
      rcases mem_insert.1 hg with rfl | hg
      · exact mem_union_left _ (mem_singleton_self _)
      · rw [mem_singleton.1 hg]; exact mem_union_right _ (mem_of_mem_erase hk')
    · rw [disjoint_singleton_right]
      intro hg
      rcases mem_insert.1 hg with e | hg
      · exact ht (e ▸ hh)
      · exact ne_of_mem_erase hk' (mem_singleton.1 hg).symm
    · by_cases e : m = z
      · subst e; exact Relation.ReflTransGen.refl
      · rw [Function.update_of_ne e] at hm; exact (hf m hm).tail hc

/-- the whole base of an agent on the chain -/
theorem deliver_chain (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (z : A)
    (hz : Relation.ReflTransGen (fun x y => I.nextC P x = some y) y z) :
    ∃ f, I.Deliver P y f (P z) ∅ ∧ (∀ m, f m ≠ none → I.Desc P m z) ∧ I.Desc P y z ∧ (z ≠ y → f z = some (I.E P z)) := by
  induction hz with
  | refl => exact ⟨_, I.deliver_nil P hP y, by simp, Relation.ReflTransGen.refl, fun h => absurd rfl h⟩
  | @tail p z hp hn ih =>
    obtain ⟨f, hd, hf, hD, _⟩ := ih
    obtain ⟨hc, hE⟩ := I.nextC_some P p z hn
    have hne : z ≠ y := fun e => I.host_not_Q0 P y hy (e ▸ hc.2.1)
    refine ⟨_, I.deliver_step P hP y z f _ (P z) (I.E P z) ∅ hd (I.child_fresh P hP p z f hc hf) (hD.tail hc) hne
      (Or.inl rfl) (by rw [hE]; exact subset_union_left) (Subset.refl _) sdiff_disjoint, fun m hm => ?_, hD.tail hc,
      fun _ => Function.update_self ..⟩
    by_cases e : m = z
    · subst e; exact Relation.ReflTransGen.refl
    · rw [Function.update_of_ne e] at hm; exact (hf m hm).tail hc

theorem deliver_cend (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) :
    ∃ f, I.Deliver P y f (P (I.cend P y)) ∅ ∧ (∀ m, f m ≠ none → I.Desc P m (I.cend P y)) ∧
      (I.cend P y ≠ y → f (I.cend P y) = some (I.E P (I.cend P y))) := by
  obtain ⟨f, h1, h2, _, h3⟩ := I.deliver_chain P hP y hy _ (I.chainEnd_cend P hP y).1
  exact ⟨f, h1, h2, h3⟩

/-- the whole base of an agent on a path along which `E_{q_i} ⊆ B_{q_{i-1}} ∪ {g}`, at the cost `{g}` -/
theorem deliver_path (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (g : G) (hg : g ∈ J P) (l : List A) :
    ∀ p, I.Desc P y p → (∃ f, I.Deliver P y f (P p) {g} ∧ ∀ m, f m ≠ none → I.Desc P m p) →
      List.IsChain (I.Child P) (p :: l) → List.IsChain (fun p q => I.E P q ⊆ P p ∪ {g}) (p :: l) →
      ∀ q ∈ l.getLast?, ∃ f, I.Deliver P y f (P q) {g} := by
  induction l with
  | nil => intro p _ _ _ _ q hq; simp at hq
  | cons z l ih =>
    intro p hp hd h1 h2 q hq
    rw [List.isChain_cons_cons] at h1 h2
    have hc := h1.1
    have hz := hp.tail hc
    have hne : z ≠ y := fun e => I.host_not_Q0 P y hy (e ▸ hc.2.1)
    have key : ∃ f, I.Deliver P y f (P z) {g} ∧ ∀ m, f m ≠ none → I.Desc P m z := by
      have : ∃ f W, I.Deliver P y f W {g} ∧ I.E P z ⊆ W ∧ ∀ m, f m ≠ none → I.Desc P m p := by
        by_cases hgE : g ∈ I.E P z
        · obtain ⟨f, hf, hf'⟩ := I.deliver_one P hP y hy p hp _ (I.child_top P p z hc)
          refine ⟨f, {I.tq P z} ∪ {g}, I.deliver_cost P y f _ _ {g} hf (singleton_subset_iff.2 hg) (Subset.refl _), ?_, hf'⟩
          have hgt : I.tq P z ≠ g := fun e => (mem_J P g).1 hg p (e ▸ I.child_top P p z hc)
          refine (eq_of_subset_of_card_le (s := {I.tq P z} ∪ {g}) (t := I.E P z) ?_ ?_).ge
          · intro x hx
            rcases mem_union.1 hx with hx | hx <;> rw [mem_singleton.1 hx]
            · exact I.tq_mem P z hc.2.1.1
            · exact hgE
          · rw [I.E_card P z hc.2.1.1, card_union_of_disjoint (disjoint_singleton.2 hgt)]; simp
        · obtain ⟨f, hf, hf'⟩ := hd
          refine ⟨f, _, hf, fun x hx => ?_, hf'⟩
          rcases mem_union.1 (h2.1 hx) with h3 | h3
          · exact h3
          · exact absurd (mem_singleton.1 h3 ▸ hx) hgE
      obtain ⟨f, W, hf, hW, hf'⟩ := this
      refine ⟨_, I.deliver_step P hP y z f W (P z) (I.E P z) {g} hf (I.child_fresh P hP p z f hc hf') hz hne (Or.inl rfl)
        (hW.trans subset_union_left) (Subset.refl _) sdiff_disjoint, fun m hm => ?_⟩
      by_cases e : m = z
      · subst e; exact Relation.ReflTransGen.refl
      · rw [Function.update_of_ne e] at hm; exact (hf' m hm).tail hc
    cases l with
    | nil => simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hq; subst hq; exact ⟨_, key.choose_spec.1⟩
    | cons z' l' => rw [List.getLast?_cons_cons] at hq; exact ih z hz key h1.2 h2.2 q hq

/-- any good of the zone can be made available at cost ∅ (used for cheap, modified and type E arcs) -/
theorem deliver_good (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (h : G) (hh : h ∈ I.zone P y) :
    ∃ f, I.Deliver P y f {h} ∅ := by
  obtain ⟨z, hz, hh⟩ := (I.mem_zone P y h).1 hh
  obtain ⟨f, hf, _⟩ := I.deliver_one P hP y hy z hz h hh
  exact ⟨f, hf⟩

/-- a pair of a good of an agent on the path and a good of `J` -/
theorem deliver_pair (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (l : List A)
    (hl : List.IsChain (I.Child P) (I.cend P y :: l)) (q : A) (hq : q ∈ l.getLast?) (h g : G) (hh : h ∈ P q) (hg : g ∈ J P) :
    ∃ f, I.Deliver P y f {h, g} {g} := by
  have hz : I.Desc P y q := (I.desc_cend P hP y).trans (I.path_desc P _ _ hl q (List.mem_of_getLast? hq)).1
  obtain ⟨f, hf, _⟩ := I.deliver_one P hP y hy q hz h hh
  exact ⟨f, I.deliver_cost P y f _ _ {g} hf (singleton_subset_iff.2 hg) (Subset.refl _)⟩

/-- options. If `T` is a claim on the end `z ≠ y` of a chain, then `z` gets its complete edge (condition F2). -/
theorem deliver_option (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G)
    (h : I.IsOption P y α) : ∃ f, I.Deliver P y f α.T α.D ∧
      (α.path = [] → I.cend P y ≠ y → f (I.cend P y) = some (I.E P (I.cend P y))) := by
  obtain ⟨_, hD, ⟨hp, hc⟩ | ⟨q, hq, hch, _, _, h, hh, g, hg, hT⟩⟩ := h
  · obtain ⟨f, h1, _, h3⟩ := I.deliver_cend P hP y hy
    refine ⟨f, I.deliver_cost P y f _ _ _ h1 (by rw [hD]; exact inter_subset_right) fun g hg => ?_, fun _ => h3⟩
    rcases mem_union.1 (hc.2.2.1 hg) with h' | h'
    · exact mem_union_left _ h'
    · exact mem_union_right _ (by rw [hD]; exact mem_inter.2 ⟨hg, h'⟩)
  · obtain ⟨f, hf⟩ := I.deliver_pair P hP y hy _ hch q hq h g hh hg
    have : α.D = {g} := by
      rw [hD, hT]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
      refine ⟨fun ⟨hx, hx'⟩ => hx.resolve_left fun e => (mem_J P x).1 hx' q (e ▸ hh), fun e => ⟨Or.inr e, e ▸ hg⟩⟩
    refine ⟨f, by rw [this, hT]; exact hf, fun e => ?_⟩
    rw [e] at hq; simp at hq

/-- landings -/
theorem deliver_landing (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G)
    (h : I.IsLanding P y α) : ∃ f, I.Deliver P y f α.T α.D := by
  obtain ⟨_, _, hT, ⟨_, _, hJ, hD⟩ | ⟨q, hq, hch, ⟨h, hh, g, hg, hK, hD⟩ | ⟨hK, g, hg, hD, hch'⟩⟩⟩ := h
  · obtain ⟨f, h1, _⟩ := I.deliver_cend P hP y hy
    refine ⟨f, I.deliver_cost P y f _ _ _ h1 (by rw [hD]; exact hJ) fun g hg => ?_⟩
    rw [hT] at hg; rw [hD]
    by_cases h' : g ∈ P (I.cend P y)
    · exact mem_union_left _ h'
    · exact mem_union_right _ (mem_sdiff.2 ⟨hg, h'⟩)
  · rw [hT, hK, hD]; exact I.deliver_pair P hP y hy _ hch q hq h g hh hg
  · rw [hT, hK, hD]
    obtain ⟨f, h1, h2, _⟩ := I.deliver_cend P hP y hy
    exact I.deliver_path P hP y hy g hg _ _ (I.desc_cend P hP y)
      ⟨f, I.deliver_cost P y f _ _ {g} h1 (singleton_subset_iff.2 hg) subset_union_left, h2⟩ hch hch' q hq

/-- a landing costs at most one good, and nothing exactly for type III -/
theorem landing_cost (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G)
    (h : I.IsLanding P y α) : α.D ⊆ J P ∧ α.D.card ≤ 1 ∧ (α.D = ∅ ↔ I.IsIII P y α) ∧ (α.T ∩ I.zone P y).Nonempty := by
  have hzo : ∀ q g, I.Desc P (I.cend P y) q → g ∈ P q → g ∈ I.zone P y := fun q g hq hg =>
    (I.mem_zone P y g).2 ⟨q, (I.desc_cend P hP y).trans hq, hg⟩
  obtain ⟨hs, _, hT, ⟨hp, ⟨x, hx⟩, hJ, hD⟩ | ⟨q, hq, hch, h⟩⟩ := h
  · have hK := I.K_card α.x hs.1.1
    have hx' := mem_inter.1 hx
    have hc := card_sdiff_add_card_inter (I.K α.x) (P (I.cend P y))
    have := card_pos.2 ⟨x, hx⟩
    refine ⟨by rw [hD]; exact hJ, by rw [hD]; omega, ⟨fun e => ⟨hp, ?_⟩, fun e => ?_⟩, ⟨x, mem_inter.2 ⟨by rw [hT]; exact hx'.1, ?_⟩⟩⟩
    · rw [hD, sdiff_eq_empty_iff_subset] at e
      refine eq_of_subset_of_card_le e ?_
      rw [hK]
      rcases hy with hy | hy
      · rw [I.cend_one P hP y hy.2.2.1, hy.2.2.1]; omega
      · rcases I.cend_eq_or P hP y with e' | e'
        · rw [e']; exact (I.inU_card P y hy).2
        · exact (I.inQ_card P _ e'.1).le
    · rw [hD, e.2]; simp
    · exact hzo _ x Relation.ReflTransGen.refl hx'.2
  · have hpath : α.path ≠ [] := fun e => by rw [e] at hq; simp at hq
    have hqd := (I.path_desc P _ _ hch q (List.mem_of_getLast? hq)).1
    rcases h with ⟨h, hh, g, hg, hK, hD⟩ | ⟨hK, g, hg, hD, _⟩
    · refine ⟨by rw [hD]; exact singleton_subset_iff.2 hg, by rw [hD]; simp, ⟨fun e => ?_, fun e => absurd e.1 hpath⟩,
        ⟨h, mem_inter.2 ⟨by rw [hT, hK]; simp, hzo q h hqd hh⟩⟩⟩
      rw [hD] at e; simp at e
    · obtain ⟨x, hx⟩ := card_pos.1 (by rw [I.K_card α.x hs.1.1]; omega : 0 < (I.K α.x).card)
      refine ⟨by rw [hD]; exact singleton_subset_iff.2 hg, by rw [hD]; simp, ⟨fun e => ?_, fun e => absurd e.1 hpath⟩,
        ⟨x, mem_inter.2 ⟨by rw [hT]; exact hx, hzo q x hqd (hK ▸ hx)⟩⟩⟩
      rw [hD] at e; simp at e

end Core
end EFX.K4
