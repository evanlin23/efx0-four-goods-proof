import Lean4k.States.Regular
/-! # Exchanges: the exchange lemma -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- `y = z_t` falls: it had `{a_y}`, there is a low agent with the same top, and the new base is `{b_y}` or `K_y` -/
def Falls (P P' : State A G) (y : A) : Prop := I.Zt P y ∧ I.LowT P (I.a y) ∧ (P' y = {I.b y} ∨ P' y = I.K y)

/-- **exchanges** -/
structure Exchange (P P' : State A G) : Prop where
  st : I.IsState P'
  /-- (E1) the good of a frozen agent that moves becomes a base again, and it goes to a low agent with this top if there is one -/
  e1 : ∀ y g, P y = {g} → I.Needed P g → P' y ≠ P y → ∃ m, P' m = {g} ∧ (I.LowT P g → I.Low P m ∧ I.a m = g)
  /-- (E2) every mover falls, or keeps or raises φ -/
  e2 : ∀ y, P' y ≠ P y → I.Falls P P' y ∨
    (I.Adm y (P' y) ∧ I.phi y (P y) ≤ I.phi y (P' y) ∧ ¬ (I.Lazy P y ∧ P' y = {I.b y}))
  /-- (E3) a new base with three goods lies in `B_o ∪ J` and strictly contains no edge of an agent other than `o` -/
  e3 : ∀ y, P' y ≠ P y → 3 ≤ (P' y).card → (P' y).card ≤ 3 ∧ ∃ o, P' o ≠ P o ∧ P' y ⊆ P o ∪ J P ∧
    (∀ x T, x ≠ o → I.IsEdge x (P x) T → ¬ T ⊂ P' y) ∧
    ((P' y ⊆ J P ∧ ∀ T, I.IsEdge o (P o) T → ¬ T ⊂ P' y) ∨
      ∀ T, I.Adm o T → T.card ≤ 2 → T ⊆ P o ∪ J P → I.phi o T ≤ I.phi o (P o))
  /-- (E4) if `y` falls to `{b_y}` then `K_y` is not strictly inside a base -/
  e4 : ∀ y, I.Falls P P' y → P' y = {I.b y} → ∀ i, ¬ I.K y ⊂ P' i

section
variable {I} {P P' : State A G} (hP : I.Regular P) (h : I.Exchange P P')
include hP h

/-- what can happen to an agent -/
theorem Exchange.cases (y : A) : I.Adm y (P' y) ∧ ((I.phi y (P y) ≤ I.phi y (P' y) ∧ ¬ I.Falls P P' y) ∨
    (I.Falls P P' y ∧ I.phi y (P y) = 1 ∧ I.phi y (P' y) = 0 ∧ ∃ m, I.Low P m ∧ I.a m = I.a y ∧ P' m = {I.a y})) := by
  by_cases hf : I.Falls P P' y
  · obtain ⟨hz, ⟨i, hi, ha⟩, hn⟩ := id hf
    have hm := I.phi_mild y hz.1
    have hne : P' y ≠ P y := fun e => by
      rw [hz.2] at e; rw [e] at hn
      rcases hn with e' | e'
      · exact I.ne_ab y (singleton_injective e')
      · exact I.K_ne_single y hz.1.1 _ e'.symm
    obtain ⟨m, h1, h2⟩ := h.e1 y _ hz.2 ⟨i, ha ▸ I.need_a i _ hi.2⟩ hne
    have h2 := h2 ⟨i, hi, ha⟩
    refine ⟨?_, Or.inr ⟨hf, by rw [hz.2]; exact hm.1, ?_, m, h2.1, h2.2, h1⟩⟩
    · rcases hn with e | e <;> rw [e]
      exacts [I.adm_b y, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz.1, rfl⟩))))]
    · rcases hn with e | e <;> rw [e]
      exacts [hm.2.1, hm.2.2]
  · by_cases e : P' y = P y
    · rw [e]; exact ⟨hP.adm y, Or.inl ⟨le_refl _, hf⟩⟩
    · have := (h.e2 y e).resolve_left hf
      exact ⟨this.1, Or.inl ⟨this.2.1, hf⟩⟩

/-- goods that are in `J` or in a base with two or more goods after an exchange were not needed before -/
theorem Exchange.loose (g : G) (hg : g ∈ J P' ∨ ∃ y, g ∈ P' y ∧ 2 ≤ (P' y).card) : I.Loose P g := by
  by_contra hl
  unfold Loose at hl; push Not at hl
  have : ∃ x, g ∈ P x := by by_contra h; push Not at h; exact hl.1 ((mem_J P g).2 h)
  obtain ⟨x, hx⟩ := this
  have hfr : I.Frozen P x := by by_contra h; exact hl.2 x h hx
  obtain ⟨g', hg', hn⟩ := hfr
  rw [hg', mem_singleton] at hx; subst hx
  obtain ⟨m, hm⟩ : ∃ m, P' m = {g} := by
    by_cases e : P' x = P x
    · exact ⟨x, e.trans hg'⟩
    · obtain ⟨m, hm, _⟩ := h.e1 x g hg' hn e; exact ⟨m, hm⟩
  have hgm : g ∈ P' m := by rw [hm]; exact mem_singleton_self g
  rcases hg with hg | ⟨y, hy, hc⟩
  · exact (mem_J P' g).1 hg m hgm
  · rw [I.unique_holder P' h.st hy hgm, hm] at hc; simp at hc

/-- a need after the exchange is an old need, or the top of an agent that falls -/
theorem Exchange.need (g : G) (y : A) (hE : I.IsEdge y (P' y) {g}) : I.Needed P g := by
  rcases (h.cases hP y).2 with ⟨hle, _⟩ | ⟨⟨hz, ⟨i, hi, ha⟩, e⟩, _⟩
  · exact ⟨y, I.P3need y _ _ (hP.adm y) (h.cases hP y).1 hle g hE⟩
  · have : ({g} : Finset G) = {I.a y} := by
      rcases e with e | e <;> rw [e] at hE
      · rcases (I.edge_b y hz.1.1 _).1 hE with h' | h'
        · exact h'
        · exact absurd h'.1.symm (I.K_ne_single y hz.1.1 g)
      · exact (I.edge_lazy y hz.1 _).1 hE
    rw [singleton_injective this]; exact ⟨i, ha ▸ I.need_a i _ hi.2⟩

theorem Exchange.valid : I.Valid P' := by
  have v2 : ∀ i, 2 ≤ (P' i).card → ∀ g ∈ P' i, ¬ I.Needed P' g := fun i hc g hg ⟨y, hE⟩ =>
    I.loose_not_needed P hP.valid g (h.loose hP g (Or.inr ⟨i, hg, hc⟩)) (h.need hP g y hE)
  refine ⟨h.st, fun g hg ⟨y, hE⟩ => I.loose_not_needed P hP.valid g (h.loose hP g (Or.inl hg)) (h.need hP g y hE), v2, ?_⟩
  intro i y T hiy hE hss
  have h1 := card_lt_card hss
  have h0 := card_pos.2 (I.edge_nonempty y _ T hE)
  have h2 : 2 ≤ T.card := by
    by_contra hc
    obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
    exact v2 i (by omega) g (hss.1 (mem_singleton_self g)) ⟨y, hE⟩
  rcases h.cases hP y with ⟨ha, ⟨hle, hnf⟩ | ⟨hf, _⟩⟩
  swap
  · -- an agent that has fallen has only the edge `K_y` with two goods
    have hz := hf.1
    rcases hf.2.2 with e | e <;> rw [e] at hE
    · rcases (I.edge_b y hz.1.1 _).1 hE with h' | h'
      · rw [h'] at h2; simp at h2
      · exact h.e4 y hf e i (h'.1 ▸ hss)
    · rw [(I.edge_lazy y hz.1 _).1 hE] at h2; simp at h2
  by_cases hi : P' i = P i
  · rw [hi] at hss
    obtain ⟨T', hT', hE'⟩ := I.P3edge y _ _ (hP.adm y) ha hle T hE (disjoint_of_subset_left hss.1 (hP.valid.disj i y hiy))
    exact hP.valid.v3 i y T' hiy hE' (lt_of_le_of_lt hT' hss)
  obtain ⟨h3, o, hmo, hsub, hno, ho⟩ := h.e3 i hi (by omega)
  -- if `T` is disjoint from the old base of `y`, it contains an old edge
  have old : Disjoint T (P y) → ∃ T', I.IsEdge y (P y) T' ∧ T' ⊂ P' i := fun hd => by
    obtain ⟨T', hT', hE'⟩ := I.P3edge y _ _ (hP.adm y) ha hle T hE hd
    exact ⟨T', hE', lt_of_le_of_lt hT' hss⟩
  have hyo : y = o := by
    by_contra hyo
    obtain ⟨T', hE', hss'⟩ := old (disjoint_left.2 fun g hg hgy => by
      rcases mem_union.1 (hsub (hss.1 hg)) with h' | h'
      · exact hyo (I.unique_holder P hP.valid.toIsState hgy h')
      · exact (mem_J P g).1 h' y hgy)
    exact hno y T' hyo hE' hss'
  subst hyo
  rcases ho with ⟨hJ, ho⟩ | ho
  · obtain ⟨T', hE', hss'⟩ := old (disjoint_left.2 fun g hg => (mem_J P g).1 (hJ (hss.1 hg)) y)
    exact ho T' hE' hss'
  · -- `T` is a pair in `B_y ∪ J`, and `y` moves
    have h4 := ho T (I.edge_adm y _ T ha hE) (by omega) (hss.1.trans hsub)
    have hk : I.KEdge y (P' y) T := by
      by_contra hk
      have := I.P2 y _ T ha hE hk; omega
    have h5 := I.phi_mild y hk.1
    have h6 : I.phi y (P y) = 0 := by rw [hk.2.2] at h4; rw [hk.2.1] at hle; omega
    have h7 := (h.e2 y hmo).resolve_left hnf
    rcases (I.phi_low y hk.1 _ (hP.adm y)).2.1 h6 with h8 | h8
    · exact hmo (hk.2.1.trans h8.symm)
    · exact h7.2.2 ⟨⟨hk.1, h8⟩, hk.2.1⟩

/-- **the exchange lemma, first part**: an exchange gives a regular state -/
theorem Exchange.regular : I.Regular P' := by
  refine ⟨h.valid hP, fun i => (h.cases hP i).1, fun i hi => ?_⟩
  have hl : I.LowT P (I.a i) := by
    rcases h.cases hP i with ⟨ha, ⟨hle, _⟩ | ⟨hf, _⟩⟩
    · have h1 := (I.phi_low i hi.1 _ ha).1.1 hi.2
      exact ⟨i, ⟨hi.1, (I.phi_low i hi.1 _ (hP.adm i)).1.2 (by omega)⟩, rfl⟩
    · exact hf.2.1
  obtain ⟨j, hj, ha⟩ := hl
  obtain ⟨z, hz, hza⟩ := hP.top j hj
  by_cases e : P' z = P z
  · exact ⟨z, ⟨hz.1, e.trans hz.2⟩, hza.trans ha⟩
  · have hn : I.Needed P (I.a z) := ⟨j, hza ▸ I.need_a j _ hj.2⟩
    obtain ⟨m, h1, h2⟩ := h.e1 z _ hz.2 hn e
    have h2 := h2 ⟨j, hj, hza.symm⟩
    exact ⟨m, ⟨h2.1.1, by rw [h1, h2.2]⟩, h2.2.trans (hza.trans ha)⟩

/-- the sum over the agents: an agent that falls loses 1, and the low agent that gets its good gains at least 1. The agents of `M` gain
and do not get the good of an agent that falls. -/
theorem Exchange.sig (M : Finset A) (hM : ∀ m ∈ M, I.phi m (P m) < I.phi m (P' m) ∧ ∀ y, I.Falls P P' y → P' m ≠ {I.a y}) :
    I.Sig P + M.card ≤ I.Sig P' := by
  classical
  set F := univ.filter fun y => I.Falls P P' y with hF
  have mF : ∀ y, y ∈ F ↔ I.Falls P P' y := by simp [hF]
  have hbal : ∀ y ∈ F, ∃ m, I.Low P m ∧ I.a m = I.a y ∧ P' m = {I.a y} := fun y hy => by
    rcases (h.cases hP y).2 with ⟨_, hn⟩ | ⟨_, _, _, hm⟩
    exacts [absurd ((mF y).1 hy) hn, hm]
  choose! β hβ using hbal
  have inj : Set.InjOn β (F : Set A) := fun y hy y' hy' e => by
    have e1 := (hβ y hy).2.2.symm.trans (e ▸ (hβ y' hy').2.2)
    refine I.unique_holder P hP.valid.toIsState (g := I.a y) ?_ ?_
    · rw [((mF y).1 hy).1.2]; exact mem_singleton_self _
    · rw [((mF y').1 hy').1.2, singleton_injective e1]; exact mem_singleton_self _
  have term : ∀ y ∈ (univ : Finset A), I.phi y (P y) + ((if y ∈ F.image β then 1 else 0) - (if y ∈ F then 1 else 0) + (if y ∈ M then 1 else 0))
      ≤ I.phi y (P' y) := by
    intro y _
    by_cases hB : y ∈ F.image β
    · obtain ⟨z, hz, rfl⟩ := mem_image.1 hB
      have hb := hβ z hz
      have h1 := (I.phi_low _ hb.1.1 _ (hP.adm (β z))).1.1 hb.1.2
      have h2 := (I.phi_mild _ hb.1.1).1
      rw [hb.2.1, ← hb.2.2] at h2
      have h3 : β z ∉ F := fun h' => by
        have h' := ((mF _).1 h').1; have := hb.1.2; rw [h'.2, val_single] at this; omega
      have h4 : β z ∉ M := fun h' => (hM _ h').2 z ((mF z).1 hz) hb.2.2
      simp only [hB, h3, h4, if_true, if_false]; omega
    · simp only [hB, if_false]
      rcases (h.cases hP y).2 with ⟨hle, hn⟩ | ⟨hf, h1, h2, _⟩
      · simp only [(mF y).not.2 hn, if_false]
        by_cases hy : y ∈ M
        · have := (hM y hy).1; simp only [hy, if_true]; omega
        · simp only [hy, if_false]; omega
      · have : y ∉ M := fun h' => by have := (hM y h').1; omega
        simp only [(mF y).2 hf, this, if_true, if_false]; omega
  have hsum := sum_le_sum term
  have cnt : ∀ S : Finset A, ∑ y, (if y ∈ S then (1:ℤ) else 0) = S.card := fun S => by simp
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, cnt, cnt, cnt, card_image_of_injOn inj] at hsum
  unfold Sig; omega

/-- **the exchange lemma, second part**: Σ does not fall -/
theorem Exchange.sig_le : I.Sig P ≤ I.Sig P' := by simpa using h.sig hP ∅ (by simp)

/-- **the exchange lemma, third part**: Σ rises if an agent rises that does not get the good of an agent that falls -/
theorem Exchange.sig_lt (m : A) (hm : I.phi m (P m) < I.phi m (P' m)) (hf : ∀ y, I.Falls P P' y → P' m ≠ {I.a y}) : I.Sig P < I.Sig P' := by
  have := h.sig hP {m} (by simpa using ⟨hm, hf⟩)
  rw [card_singleton] at this; push_cast at this; omega
end

/-- at a maximal state such an exchange is impossible -/
theorem Maximal.no_exchange {P P' : State A G} (hP : I.Maximal P) (h : I.Exchange P P') (m : A) (hm : I.phi m (P m) < I.phi m (P' m))
    (hf : ∀ y, I.Falls P P' y → P' m ≠ {I.a y}) : False := by
  have := hP.max P' (h.regular hP.toRegular); have := h.sig_lt hP.toRegular m hm hf; omega

/-! ### New states from moves -/

/-- `N i m B`: move `i` gives the new base `B` to the agent `m`. The goods of move `i` come from `Src i`. If the sources are disjoint and
every agent that loses a good gets a new base, then there is a new state. -/
theorem apply_moves {ι : Type} (P : State A G) (hP : I.IsState P) (N : ι → A → Finset G → Prop) (Src : ι → Finset G)
    (sub : ∀ i m B, N i m B → B ⊆ I.R m) (src : ∀ i m B, N i m B → B ⊆ Src i)
    (sd : ∀ i j m m' B B', N i m B → N j m' B' → i ≠ j → Disjoint (Src i) (Src j))
    (dj : ∀ i m m' B B', N i m B → N i m' B' → m ≠ m' → Disjoint B B')
    (uq : ∀ i j m B B', N i m B → N j m B' → B = B')
    (fr : ∀ i m B g x, N i m B → g ∈ B → g ∈ P x → ∃ j B', N j x B') :
    ∃ P' : State A G, I.IsState P' ∧ (∀ i m B, N i m B → P' m = B) ∧ ∀ m, (∀ i B, ¬ N i m B) → P' m = P m := by
  classical
  let P' : State A G := fun m => if h : ∃ B, ∃ i, N i m B then h.choose else P m
  have e1 : ∀ i m B, N i m B → P' m = B := fun i m B h => by
    have h' : ∃ B, ∃ i, N i m B := ⟨B, i, h⟩
    simp only [P', dif_pos h']
    obtain ⟨j, hj⟩ := h'.choose_spec
    exact uq j i m _ _ hj h
  have e2 : ∀ m, (∀ i B, ¬ N i m B) → P' m = P m := fun m h => by
    have h' : ¬ ∃ B, ∃ i, N i m B := fun ⟨B, i, hi⟩ => h i B hi
    simp only [P', dif_neg h']
  have cs : ∀ m, (∃ i, N i m (P' m)) ∨ ((∀ i B, ¬ N i m B) ∧ P' m = P m) := fun m => by
    by_cases h : ∃ i B, N i m B
    · obtain ⟨i, B, h⟩ := h; exact Or.inl ⟨i, by rw [e1 i m B h]; exact h⟩
    · push Not at h; exact Or.inr ⟨h, e2 m h⟩
  have half : ∀ m m' i, N i m (P' m) → (∀ i B, ¬ N i m' B) → P' m' = P m' → Disjoint (P' m) (P' m') := fun m m' i h h' e =>
    disjoint_left.2 fun g hg hg' => by
      rw [e] at hg'; obtain ⟨j, B', hj⟩ := fr i m _ g m' h hg hg'; exact h' j B' hj
  refine ⟨P', ⟨fun m => ?_, fun m m' hne => ?_⟩, e1, e2⟩
  · rcases cs m with ⟨i, h⟩ | ⟨_, e⟩
    · exact sub i m _ h
    · rw [e]; exact hP.sub m
  · rcases cs m with ⟨i, h⟩ | ⟨h, e⟩ <;> rcases cs m' with ⟨j, h'⟩ | ⟨h', e'⟩
    · by_cases hij : i = j
      · subst hij; exact dj i m m' _ _ h h' hne
      · exact disjoint_of_subset_left (src i m _ h) (disjoint_of_subset_right (src j m' _ h') (sd i j m m' _ _ h h' hij))
    · exact half m m' i h h' e'
    · exact (half m' m j h' h e).symm
    · rw [e, e']; exact hP.disj m m' hne

end Core
end EFX.K4
