import Lean4k.S6.L6_3
/-! # Placing one good (ALGO_TARGET4 4.2 for a pile with one good) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- if no arc of `v` costs at most `{g}`, then some agent in the zone of `v` can hold `g` -/
theorem place_one (P : State A G) (hP : I.Max2 P) (v : A) (hv : I.InU P v) (g : G) (hg : g ∈ J P)
    (hno : ∀ α, α.D ⊆ {g} → ¬ I.IsOption P v α ∧ ¬ I.IsLanding P v α) :
    ∃ y, I.Desc P v y ∧ ∀ j T, j ≠ y → I.IsEdge j (P j) T → ¬ T ⊂ P y ∪ {g} := by
  classical
  have nJ : ∀ {g i}, g ∈ J P → g ∉ P i := fun {g i} h => (mem_J P g).1 h i
  have hsv : I.InS P v ∨ I.InU P v := Or.inr hv
  set z := I.cend P v with hzdef
  have hzv : I.Desc P v z := I.desc_cend P hP v
  have hzc : (P z).card ≤ 2 := (I.cend_card P hP v hv).2.2.1
  have hzf : I.Free P z := I.host_free P hP v hsv
  have two : ∀ y, I.Free P y → ∀ x T, I.IsEdge x (P x) T → T ⊂ P y ∪ {g} → 2 ≤ T.card := by
    intro y hy x T hE hss
    by_contra hc
    have h0 := card_pos.2 (I.edge_nonempty x _ T hE)
    obtain ⟨g', rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
    refine I.not_needed P hP.valid y hy g' ?_ ⟨x, hE⟩
    exact mem_union.2 ((mem_union.1 (hss.1 (mem_singleton_self g'))).imp id fun h => by rw [mem_singleton.1 h]; exact hg)
  by_cases hΔ : ∃ c, I.Child P z c ∧ g ∈ I.E P c
  · -- `g` goes to the end of a maximal path
    obtain ⟨c, hc, hgE⟩ := hΔ
    obtain ⟨l, y, h1, h2, h3, h4⟩ := I.descend P hP g c
    have hE : I.E P c ⊆ P z ∪ {g} := by
      have ht := I.child_top P z c hc
      have hne : I.tq P c ≠ g := fun e => nJ hg (e ▸ ht)
      have h5 : ({I.tq P c, g} : Finset G) ⊆ I.E P c := by
        intro x hx; rcases mem_insert.1 hx with rfl | hx
        · exact I.tq_mem P c hc.2.1.1
        · rw [mem_singleton.1 hx]; exact hgE
      rw [← eq_of_subset_of_card_le h5 (by rw [I.E_card P c hc.2.1.1, card_pair hne])]
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact mem_union_left _ ht
      · exact mem_union_right _ hx
    have k1 : y ∈ (c :: l).getLast? := h1
    have k2 : List.IsChain (I.Child P) (z :: c :: l) := List.isChain_cons_cons.2 ⟨hc, h2⟩
    have k3 : List.IsChain (fun p q => I.E P q ⊆ P p ∪ {g}) (z :: c :: l) := List.isChain_cons_cons.2 ⟨hE, h3⟩
    obtain ⟨hyd, hyQ⟩ := I.path_desc P _ _ k2 y (List.mem_of_getLast? k1)
    have hyc := I.inQ_card P _ hyQ.1
    refine ⟨y, hzv.trans hyd, fun j T hjy hE' hss => ?_⟩
    have hT2 := two y (I.lemma4_4a P hP _ hyQ.1).1 j T hE' hss
    have hTs : ∀ g' ∈ T, g' ∈ P y ∨ g' = g := fun g' h => (mem_union.1 (hss.1 h)).imp id mem_singleton.1
    have hcT := card_lt_card hss
    have hcU := card_union_le (P y) {g}
    rw [card_singleton] at hcU
    have hcase : T = P y ∨ ∃ h ∈ P y, T = {h, g} := by
      by_cases hgT : g ∈ T
      · right
        obtain ⟨h, hh⟩ : ∃ h, T.erase g = {h} := card_eq_one.1 (by rw [card_erase_of_mem hgT]; omega)
        have hh' : h ∈ T.erase g := by rw [hh]; exact mem_singleton_self h
        refine ⟨h, (hTs h (mem_of_mem_erase hh')).resolve_right (ne_of_mem_erase hh'), ?_⟩
        rw [← insert_erase hgT, hh, pair_comm]
      · left
        exact eq_of_subset_of_card_le (fun g' h => (hTs g' h).resolve_right fun e => hgT (e ▸ h)) (by omega)
    by_cases hsoft : I.Soft P j ∧ T = I.K j
    · obtain ⟨hs, rfl⟩ := hsoft
      by_cases hjv : j = v
      · subst hjv
        have hd : ∃ f, I.Deliver P j f (I.K j) {g} := by
          rcases hcase with e | ⟨h, hh, e⟩ <;> rw [e]
          · obtain ⟨f, h1', h2', _⟩ := I.deliver_cend P hP j hsv
            exact I.deliver_path P hP j hsv g hg _ _ hzv
              ⟨f, I.deliver_cost P j f _ _ {g} h1' (singleton_subset_iff.2 hg) subset_union_left, h2'⟩ k2 k3 _ k1
          · exact I.deliver_pair P hP j hsv _ k2 _ k1 h g hh hg
        obtain ⟨f, hf⟩ := hd
        obtain ⟨h, hh, hhK⟩ : ∃ h ∈ P y, h ∈ I.K j := by
          rcases hcase with e | ⟨h, hh, e⟩
          · obtain ⟨k, hk⟩ := I.edge_nonempty _ _ _ hE'; exact ⟨k, e ▸ hk, hk⟩
          · exact ⟨h, hh, by rw [e]; exact mem_insert_self _ _⟩
        exact I.self_land P hP j hs f {g} hf y h hjy.symm (hzv.trans hyd) hh hhK
      · refine (hno ⟨j, I.K j, c :: l, {g}⟩ subset_rfl).2 ⟨hs, hjv, rfl, Or.inr ⟨y, k1, k2, ?_⟩⟩
        rcases hcase with e | ⟨h, hh, e⟩
        · exact Or.inr ⟨e, g, hg, rfl, k3⟩
        · exact Or.inl ⟨h, hh, g, hg, e, rfl⟩
    · by_cases hjQ : I.InQ0 P j
      · have hTE : T = I.E P j := (I.tab_edge _ _ _ hjQ.1).1 hE'
        refine h4 j (I.lemma4_5a P hP j _ hjQ (Or.inr (Or.inl hyQ.1)) hjy fun g' hg' => ?_) fun g' hg' => ?_
        · exact mem_union.2 ((hTs g' (hTE ▸ hg')).imp id fun h => by rw [h]; exact hg)
        · exact mem_union.2 ((hTs g' (hTE ▸ hg')).imp id mem_singleton.2)
      · rcases hcase with e | ⟨h, hh, e⟩
        · refine hyQ.2 ?_
          by_cases hQ : I.InQ P j
          · have hH : I.InH P j := by by_contra h; exact hjQ ⟨hQ, h⟩
            exact .step _ j hyQ.1 hH (e.symm.trans ((I.tab_edge _ _ _ hQ).1 hE'))
          · exact .base _ j hyQ.1 hQ ⟨e ▸ hE', fun h => hsoft ⟨h.1, e.trans h.2⟩⟩
        · refine (hno ⟨j, T, c :: l, T ∩ J P⟩ fun g' hg' => ?_).1
            ⟨hjQ, rfl, Or.inr ⟨y, k1, k2, hjy, ⟨hE', hsoft⟩, h, hh, g, hg, e⟩⟩
          have := mem_inter.1 hg'
          exact mem_singleton.2 ((hTs g' this.1).resolve_left (nJ this.2))
  · -- `g` goes to `e(v)`
    refine ⟨z, hzv, fun j T hjz hE hss => ?_⟩
    have hne : (univ.filter fun T : Finset G => T ⊂ P z ∪ {g} ∧ ∃ x, x ≠ z ∧ I.IsEdge x (P x) T).Nonempty :=
      ⟨T, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hss, j, hjz, hE⟩⟩
    obtain ⟨T₀, hT₀, hmin⟩ := exists_min_image _ card hne
    simp only [mem_filter, mem_univ, true_and] at hT₀ hmin
    obtain ⟨hTB, x, hxz, hxE⟩ := hT₀
    have hT2 := two z hzf x T₀ hxE hTB
    have inY : ∀ g' ∈ T₀, g' ∉ P z → g' = g := fun g' h h' => mem_singleton.1 ((mem_union.1 (hTB.1 h)).resolve_left h')
    by_cases hsoft : I.Soft P x ∧ T₀ = I.K x
    · obtain ⟨hs, rfl⟩ := hsoft
      have hxv : x ≠ v := by
        rintro rfl; exact hxz (I.cend_one P hP _ (by rw [hs.2.2]; simp)).symm
      have hD : I.K x \ P z ⊆ {g} := fun g' h => mem_singleton.2 (inY g' (mem_sdiff.1 h).1 (mem_sdiff.1 h).2)
      by_cases hm : (I.K x ∩ P z).Nonempty
      · exact (hno ⟨x, I.K x, [], I.K x \ P z⟩ hD).2 ⟨hs, hxv, rfl, Or.inl ⟨rfl, hm, hD.trans (singleton_subset_iff.2 hg), rfl⟩⟩
      · have : I.K x ⊆ {g} := fun g' h => mem_singleton.2 (inY g' h fun h' => hm ⟨g', mem_inter.2 ⟨h, h'⟩⟩)
        have := card_le_card this
        rw [card_singleton] at this; omega
    · have hsub : T₀ ⊆ P z ∪ J P := hTB.1.trans (union_subset_union_right (singleton_subset_iff.2 hg))
      by_cases hxQ : I.InQ0 P x
      · have hTE : T₀ = I.E P x := (I.tab_edge _ _ _ hxQ.1).1 hxE
        have hhost : I.InS P z ∨ I.InQ P z ∨ I.InU P z := by
          rcases I.cend_eq_or P hP v with e | e
          · rw [hzdef, e]; exact Or.inr (Or.inr hv)
          · exact Or.inr (Or.inl e.1)
        have hch := I.lemma4_5a P hP x z hxQ hhost hxz (hTE ▸ hsub)
        have h1 := I.no_chain_child P hP v x hch
        have : ¬ T₀ ⊆ P z := fun h => h1 (hTE ▸ eq_of_subset_of_card_le h (by rw [hTE, I.E_card P x hxQ.1]; exact hzc))
        obtain ⟨g', hg', hgz⟩ := not_subset.1 this
        exact hΔ ⟨x, hch, hTE ▸ inY g' hg' hgz ▸ hg'⟩
      · refine (hno ⟨x, T₀, [], T₀ ∩ J P⟩ fun g' h => ?_).1
          ⟨hxQ, rfl, Or.inl ⟨rfl, hxz, ⟨hxE, hsoft⟩, hsub, fun y T' hy hE' hss' => ?_⟩⟩
        · have := mem_inter.1 h; exact mem_singleton.2 (inY g' this.1 (nJ this.2))
        · have := hmin T' ⟨hss'.trans hTB, y, hy, hE'⟩
          have h5 : T'.card < T₀.card := card_lt_card hss'
          omega

end Core
end EFX.K4
