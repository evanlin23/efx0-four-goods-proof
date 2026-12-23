import Lean4k.S4.L4_4
/-! # Lemma 4.5: children -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem inQ_card (P : State A G) (q : A) (h : I.InQ P q) : (P q).card = 2 := (I.tab_facts q _ h).2.2.1
theorem E_card (P : State A G) (q : A) (h : I.InQ P q) : (I.E P q).card = 2 := (I.tab_facts q _ h).2.2.2.1
theorem tq_mem (P : State A G) (q : A) (h : I.InQ P q) : I.tq P q ∈ I.E P q := (I.tab_facts q _ h).2.2.2.2.1

theorem inU_card (P : State A G) (u : A) (h : I.InU P u) : 1 ≤ (P u).card ∧ (P u).card ≤ 2 := by
  rcases h with h | h
  · rw [h.2.2]; simp
  · rw [h.2, I.K_card u h.1.1]; simp

theorem lazy_not_Q (P : State A G) (u : A) (h : I.Lazy P u) : ¬ I.InQ P u := by
  intro hq
  have hn := I.tab_num u _ hq
  have hm := h.1.2
  have hv : I.val u (P u) = I.v u (I.c u) + I.v u (I.d u) := by rw [h.2, I.val_K u h.1.1]
  have ha : I.a u ∉ P u := by
    rw [h.2, K, mem_insert, mem_singleton, not_or]; exact ⟨I.ne_ac u, I.ne_ad u⟩
  have := hn.2.1 ha; omega

theorem inU_not_Q (P : State A G) (u : A) (h : I.InU P u) : ¬ I.InQ P u := by
  rcases h with h | h
  · intro hq; have := I.inQ_card P u hq; rw [h.2.2] at this; simp at this
  · exact I.lazy_not_Q P u h

theorem inS_not_Q (P : State A G) (o : A) (h : I.InS P o) : ¬ I.InQ P o := fun hq => by
  have := I.inQ_card P o hq; have := h.2.2.1; omega

theorem host_card (P : State A G) (y : A) (h : I.InS P y ∨ I.InQ P y ∨ I.InU P y) : 1 ≤ (P y).card ∧ (P y).card ≤ 2 := by
  rcases h with h | h | h
  · rw [h.2.2.1]; simp
  · rw [I.inQ_card P y h]; simp
  · exact I.inU_card P y h

theorem child_top (P : State A G) (o q : A) (h : I.Child P o q) : I.tq P q ∈ P o := by
  rcases h.2.2.2 with h' | h'
  · exact h'.2
  · rw [← h'.2]; exact I.tq_mem P q h.2.1.1

theorem parent_unique (P : State A G) (hP : I.TT P) (o o' q : A) (h : I.Child P o q) (h' : I.Child P o' q) : o = o' :=
  I.unique_holder P hP.valid.toIsState (I.child_top P o q h) (I.child_top P o' q h')

/-- **Lemma 4.5 (a)** -/
theorem lemma4_5a (P : State A G) (hP : I.Max2 P) (x y : A) (hx : I.InQ0 P x) (hy : I.InS P y ∨ I.InQ P y ∨ I.InU P y)
    (hne : x ≠ y) (h : I.E P x ⊆ P y ∪ J P) : I.Child P y x := by
  have h4 := I.lemma4_4a P hP x hx.1
  refine ⟨hy, hx, hne, ?_⟩
  by_cases hL : I.Locked x
  · refine Or.inr ⟨hL, eq_of_subset_of_card_le (fun g hg => ?_) (by rw [I.E_card P x hx.1]; exact (I.host_card P y hy).2)⟩
    exact (mem_union.1 (h hg)).resolve_right fun hJ => disjoint_left.1 (h4.2.2.2 hL) hg hJ
  · exact Or.inl ⟨hL, (mem_union.1 (h (I.tq_mem P x hx.1))).resolve_right h4.2.2.1⟩

/-- an exchange among free agents in which nobody loses φ, somebody gains, and all new bases have at most two goods -/
theorem free_exchange (P P' : State A G) (hP : I.Max2 P) (hf : ∀ i, P' i ≠ P i → I.Free P i)
    (hd : ∀ i j, i ≠ j → Disjoint (P' i) (P' j)) (ha : ∀ i, I.Adm i (P' i)) (h : ∀ i, I.phi i (P i) ≤ I.phi i (P' i))
    (x : A) (hx : I.phi x (P x) < I.phi x (P' x)) (hc : ∀ i, P' i ≠ P i → (P' i).card ≤ 2)
    (hg : ∀ i, P' i ≠ P i → ∀ g ∈ P' i, g ∈ J P ∨ ∃ j, I.Free P j ∧ g ∈ P j) : False := by
  refine I.no_improve P P' hP (I.lemma3_2 P P' hP.valid ⟨fun i => I.adm_sub i (ha i), hd⟩ hP.adm ha h (fun g hgJ => ?_)
    (fun i hi _ => hg i hi) (fun i j T _ hi h3 => ?_)) ha h x hx (I.tops_of_free P P' hP.toTT hf)
  · by_cases h1 : g ∈ J P
    · exact Or.inl h1
    · rw [mem_J] at h1; push Not at h1
      obtain ⟨i, hi⟩ := h1
      refine Or.inr ⟨i, hf i fun e => ?_, hi⟩
      exact (mem_J P' g).1 hgJ i (by rw [e]; exact hi)
  · have := hc i hi; omega

/-- **Lemma 4.5 (b)** -/
theorem lemma4_5b (P : State A G) (hP : I.Max2 P) (q : A) : ¬ Relation.TransGen (I.Child P) q q := by
  classical
  intro hq
  set W : Finset A := univ.filter fun x => Relation.TransGen (I.Child P) q x ∧ Relation.TransGen (I.Child P) x q with hW
  have mW : ∀ x, x ∈ W ↔ Relation.TransGen (I.Child P) q x ∧ Relation.TransGen (I.Child P) x q := by simp [hW]
  have hqW : q ∈ W := (mW q).2 ⟨hq, hq⟩
  -- every member has a parent in W
  have hpar : ∀ x ∈ W, ∃ y ∈ W, I.Child P y x := by
    intro x hx
    obtain ⟨h1, h2⟩ := (mW x).1 hx
    obtain ⟨y, hy, hyx⟩ := Relation.TransGen.tail'_iff.1 (h2.trans h1 : Relation.TransGen (I.Child P) x x)
    have hyx' : Relation.TransGen (I.Child P) y x := Relation.TransGen.single hyx
    refine ⟨y, (mW y).2 ⟨?_, hyx'.trans h2⟩, hyx⟩
    exact Relation.TransGen.trans_left h1 hy
  -- every member has a child in W
  have hchi : ∀ x ∈ W, ∃ y ∈ W, I.Child P x y := by
    intro x hx
    obtain ⟨h1, h2⟩ := (mW x).1 hx
    obtain ⟨y, hxy, hy⟩ := Relation.TransGen.head'_iff.1 (h2.trans h1 : Relation.TransGen (I.Child P) x x)
    refine ⟨y, (mW y).2 ⟨h1.tail hxy, ?_⟩, hxy⟩
    exact Relation.TransGen.trans_right hy h2
  choose! par hparW hparC using hpar
  have hsurj : ∀ x ∈ W, ∃ y ∈ W, par y = x := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hchi x hx
    exact ⟨y, hy, I.parent_unique P hP.toTT _ _ y (hparC y hy) hxy⟩
  have hinj : ∀ x ∈ W, ∀ y ∈ W, par x = par y → x = y := by
    have : Set.InjOn par (W : Set A) :=
      Finset.injOn_of_surjOn_of_card_le par (t := W) (fun y hy => hparW y hy)
        (fun y hy => by obtain ⟨z, hz, e⟩ := hsurj y hy; exact ⟨z, hz, e⟩) (le_refl _)
    exact fun x hx y hy e => this hx hy e
  have hQ : ∀ x ∈ W, I.InQ0 P x := fun x hx => (hparC x hx).2.1
  have hfree : ∀ x ∈ W, I.Free P x := fun x hx => (I.lemma4_4a P hP x (hQ x hx).1).1
  by_cases hall : ∀ x ∈ W, I.Locked x
  · -- all bases are handed on
    have hE : ∀ x ∈ W, I.E P x = P (par x) := fun x hx =>
      ((hparC x hx).2.2.2.resolve_left fun h => h.1 (hall x hx)).2
    let P' : State A G := fun x => if x ∈ W then P (par x) else P x
    have e1 : ∀ x ∈ W, P' x = P (par x) := fun x hx => if_pos hx
    have e2 : ∀ x, x ∉ W → P' x = P x := fun x hx => if_neg hx
    have key : ∀ x ∈ W, I.Adm x (P' x) ∧ I.phi x (P x) < I.phi x (P' x) := by
      intro x hx
      have hf := I.tab_facts x _ (hQ x hx).1
      rw [e1 x hx, ← hE x hx]
      exact I.safe_gt x _ _ hf.1 (hQ x hx).1.2.1 sdiff_subset hf.2.2.2.2.2.1
    have chW : ∀ i, P' i ≠ P i → i ∈ W := fun i hi => by by_contra h; exact hi (e2 i h)
    refine I.free_exchange P P' hP (fun i hi => hfree i (chW i hi)) (fun i j hij => ?_) (fun i => ?_) (fun i => ?_) q (key q hqW).2
      (fun i hi => ?_) (fun i hi g hg => ?_)
    · by_cases hi : i ∈ W <;> by_cases hj : j ∈ W
      · rw [e1 i hi, e1 j hj]; exact hP.valid.disj _ _ fun e => hij (hinj i hi j hj e)
      · rw [e1 i hi, e2 j hj]; exact hP.valid.disj _ _ fun e => hj (e ▸ hparW i hi)
      · rw [e2 i hi, e1 j hj]; exact hP.valid.disj _ _ fun e => hi (e ▸ hparW j hj)
      · rw [e2 i hi, e2 j hj]; exact hP.valid.disj _ _ hij
    · by_cases hi : i ∈ W
      · exact (key i hi).1
      · rw [e2 i hi]; exact hP.adm i
    · by_cases hi : i ∈ W
      · exact (key i hi).2.le
      · rw [e2 i hi]
    · rw [e1 i (chW i hi)]; exact (I.inQ_card P _ (hQ _ (hparW i (chW i hi))).1).le
    · rw [e1 i (chW i hi)] at hg; exact Or.inr ⟨_, hfree _ (hparW i (chW i hi)), hg⟩
  · push Not at hall
    obtain ⟨x₀, hx₀, hx₀L⟩ := hall
    -- `chi x` is the child of `x` in W, `k x` the good of `P x` that is kept
    choose! chi hchiW hchiC using hchi
    have hkeep : ∀ x ∈ W, ∃ k ∈ P x, k ≠ I.tq P (chi x) := by
      intro x hx
      have h2 := I.inQ_card P x (hQ x hx).1
      have h3 := card_erase_of_mem (I.child_top P x _ (hchiC x hx))
      obtain ⟨k, hk⟩ := card_pos.1 (by rw [h3, h2]; omega : 0 < ((P x).erase (I.tq P (chi x))).card)
      exact ⟨k, mem_of_mem_erase hk, (mem_erase.1 hk).1⟩
    have : Nonempty G := ⟨I.a q⟩
    choose! k hkP hkne using hkeep
    let P' : State A G := fun x => if x ∈ W then {I.tq P x, k x} else P x
    have e1 : ∀ x ∈ W, P' x = {I.tq P x, k x} := fun x hx => if_pos hx
    have e2 : ∀ x, x ∉ W → P' x = P x := fun x hx => if_neg hx
    have key := fun x (hx : x ∈ W) => I.lemma4_4b x _ (hQ x hx).1 (k x) (hkP x hx)
    have chW : ∀ i, P' i ≠ P i → i ∈ W := fun i hi => by by_contra h; exact hi (e2 i h)
    -- where a new good comes from
    have src : ∀ x ∈ W, ∀ g ∈ P' x, (g = I.tq P x ∧ g ∈ P (par x)) ∨ (g = k x ∧ g ∈ P x) := by
      intro x hx g hg
      rw [e1 x hx, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact Or.inl ⟨rfl, I.child_top P _ x (hparC x hx)⟩
      · exact Or.inr ⟨rfl, hkP x hx⟩
    have chipar : ∀ x ∈ W, chi (par x) = x := fun x hx =>
      hinj _ (hchiW _ (hparW x hx)) x hx (I.parent_unique P hP.toTT _ _ _ (hparC _ (hchiW _ (hparW x hx))) (hchiC _ (hparW x hx)))
    refine I.free_exchange P P' hP (fun i hi => hfree i (chW i hi)) (fun i j hij => ?_) (fun i => ?_) (fun i => ?_) x₀
      (by rw [e1 x₀ hx₀]; exact (key x₀ hx₀).2.2 hx₀L) (fun i hi => ?_) (fun i hi g hg => ?_)
    · have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
      rw [disjoint_left]
      intro g hgi hgj
      by_cases hi : i ∈ W <;> by_cases hj : j ∈ W
      · rcases src i hi g hgi with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases src j hj g hgj with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · exact hij (hinj i hi j hj (uh a2 b2))
        · have : par i = j := uh a2 b2
          exact hkne j hj (by rw [← b1, ← this, chipar i hi]; exact a1)
        · have : par j = i := uh b2 a2
          exact hkne i hi (by rw [← a1, ← this, chipar j hj]; exact b1)
        · exact hij (uh a2 b2)
      · rw [e2 j hj] at hgj
        rcases src i hi g hgi with ⟨_, a2⟩ | ⟨_, a2⟩
        · exact hj (uh a2 hgj ▸ hparW i hi)
        · exact hij (uh a2 hgj)
      · rw [e2 i hi] at hgi
        rcases src j hj g hgj with ⟨_, a2⟩ | ⟨_, a2⟩
        · exact hi (uh a2 hgi ▸ hparW j hj)
        · exact hij (uh hgi a2)
      · rw [e2 i hi] at hgi; rw [e2 j hj] at hgj; exact hij (uh hgi hgj)
    · by_cases hi : i ∈ W
      · rw [e1 i hi]; exact (key i hi).1
      · rw [e2 i hi]; exact hP.adm i
    · by_cases hi : i ∈ W
      · rw [e1 i hi]; exact (key i hi).2.1
      · rw [e2 i hi]
    · rw [e1 i (chW i hi)]; exact card_le_two
    · rcases src i (chW i hi) g hg with ⟨_, a2⟩ | ⟨_, a2⟩
      · exact Or.inr ⟨_, hfree _ (hparW i (chW i hi)), a2⟩
      · exact Or.inr ⟨_, hfree _ (chW i hi), a2⟩

end Core
end EFX.K4
