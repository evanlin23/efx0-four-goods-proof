import Lean4k.Exchanges.Frozen
/-! # Exchanges: pair holders, children, zones -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem safe_pair (q : A) (h4 : ¬ I.Rank3 q) {x y : G} (hx : x ∈ I.R q) (hy : y ∈ I.R q) (hne : x ≠ y)
    (h : I.v q (I.a q) + I.v q (I.b q) + I.v q (I.c q) + I.v q (I.d q) ≤ 2 * (I.v q x + I.v q y)) : I.Safe q {x, y} := by
  rw [I.safe_iff q (I.sub2 q hx hy), I.val_pair q hne, I.val4 q h4 (subset_refl _)]
  simp only [aR, bR, cR, dR, if_true]; exact h

/-- **pair holders, (b)**: for `k ∈ B` the pair `{t, k}` is admissible and not worse than `B` -/
theorem pair_adm (q : A) (B : Finset G) (hq : I.Tab q B) (k : G) (hk : k ∈ B) :
    I.Adm q {I.topE q B, k} ∧ I.phi q B ≤ I.phi q {I.topE q B, k} ∧ (¬ I.Locked q → I.phi q B < I.phi q {I.topE q B, k}) := by
  have hf := I.tab_facts q B hq
  have hn := I.tab_num q B hq
  have hB := hf.2.1
  have h4 := hq.1
  have hlive := hq.2.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 q h4
  have N := I.num4 q h4
  have hkR := hB hk
  have ht := (mem_sdiff.1 hf.2.2.2.2.1)
  have hne : I.topE q B ≠ k := fun e => ht.2 (e ▸ hk)
  have live := (not_congr (I.safe_iff q hB)).1 hlive
  rw [I.val4 q h4 (subset_refl _)] at live
  simp only [aR, bR, cR, dR, if_true] at live
  have fin : I.Safe q {I.topE q B, k} → I.Adm q {I.topE q B, k} ∧ I.phi q B ≤ I.phi q {I.topE q B, k} ∧
      (¬ I.Locked q → I.phi q B < I.phi q {I.topE q B, k}) := fun hs => by
    have := I.safe_gt q B _ hf.1 hlive (I.sub2 q ht.1 hkR) hs
    exact ⟨this.1, this.2.le, fun _ => this.2⟩
  rcases hq.2.2 with ⟨hL, hsub, hc, hv⟩ | ⟨hL, e⟩ | ⟨hL, e, hv⟩ | ⟨hL, e⟩
  · refine fin (I.safe_pair q h4 ht.1 hkR hne ?_)
    rw [(hn.2.2.2.2.2.2 hL).1]
    have hL' : I.v q (I.a q) < I.v q (I.b q) + I.v q (I.d q) → I.v q (I.b q) + I.v q (I.c q) ≤ I.v q (I.a q) + I.v q (I.d q) := fun h => by
      by_contra hc; exact hL ⟨h4, h, by omega⟩
    have ha := (I.subT3_iff q hB).1 hsub
    rw [I.val4 q h4 hB] at live hv
    rw [I.card4 q h4 hB] at hc
    have hd : I.v q (I.d q) ≤ I.v q k := by
      rcases (I.mem_R q k).1 hkR with rfl | rfl | rfl | rfl <;> omega
    by_cases kb : I.b q ∈ B <;> by_cases kc : I.c q ∈ B <;> by_cases kd : I.d q ∈ B <;>
      simp only [ha, kb, kc, kd, if_true, if_false] at live hv hc <;> omega
  · have hL' := hL.2
    have htop : I.topE q B = I.a q := by
      unfold topE; rw [if_neg]; intro h; have : I.a q ∈ B := by rw [h]; simp
      rw [e] at this; simp [n1, n3] at this
    rw [htop] at fin ⊢
    rw [e, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact fin (I.safe_pair q h4 (I.aR q) (I.bR q) n1 (by omega))
    · have ha : I.Adm q {I.a q, I.d q} := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hL, rfl⟩))))
      refine ⟨ha, (I.phi_eq_of_piv q _ _ hf.1 ha ?_).le, fun h => absurd hL h⟩
      rw [(I.piv_ad q _ ⟨hL, rfl⟩).1, I.piv_eq q B, e, I.val_pair q n5]
      · push_cast; rfl
      · rintro ⟨_, h⟩; have : I.a q ∈ B := by rw [h]; simp
        rw [e] at this; simp [n1, n3] at this
  · have hL' := hL.2
    have hna : I.a q ∉ B := by rw [e]; simp [n2, n3]
    have htop : I.topE q B = I.a q := by
      unfold topE; rw [if_neg]; intro h; exact hna (by rw [h]; simp)
    rw [htop] at fin ⊢
    rw [e, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact fin (I.safe_pair q h4 (I.aR q) (I.cR q) n2 (by omega))
    · have ha : I.Adm q {I.a q, I.d q} := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hL, rfl⟩))))
      have : I.phi q B < I.phi q {I.a q, I.d q} := by
        refine I.phi_strict q _ _ hf.1 ha ?_ ?_
        · rw [(I.piv_ad q _ ⟨hL, rfl⟩).1, I.piv_eq q B (fun h => hna (by rw [h.2]; simp)), e, I.val_pair q n6]; push_cast; omega
        · rintro ⟨hm, _⟩; have := hm.2.2; omega
      exact ⟨ha, this.le, fun _ => this⟩
  · have hL' := hL.2
    have htop : I.topE q B = I.b q := by unfold topE; rw [if_pos e]
    rw [htop] at fin ⊢
    rw [e, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact fin (I.safe_pair q h4 (I.bR q) (I.aR q) n7 (by omega))
    · have ha : I.Adm q {I.b q, I.d q} := by
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, card_pair n5, ?_⟩)))
        · rw [I.subT3_iff q (I.sub2 q (I.bR q) (I.dR q))]; simp [n1, n3]
        · rw [I.val_pair q n5]; exact hL'.1
      refine ⟨ha, (I.phi_eq_of_piv q _ _ hf.1 ha ?_).le, fun h => absurd hL h⟩
      rw [(I.piv_ad q _ ⟨hL, e⟩).1, I.piv_eq q, I.val_pair q n5]
      · push_cast; rfl
      · rintro ⟨_, h⟩; have : I.a q ∈ ({I.b q, I.d q} : Finset G) := by rw [h]; simp
        simp [n1, n3] at this

/-- if `t` or, for a locked agent, any good of `E` is available, there is a better pair -/
theorem better_pair (q : A) (B : Finset G) (hq : I.Tab q B) (e : G) (he : e ∈ I.R q \ B) (h : e = I.topE q B ∨ I.Locked q) :
    ∃ k ∈ B, I.Adm q {e, k} ∧ I.phi q B < I.phi q {e, k} := by
  have hf := I.tab_facts q B hq
  have h4 := hq.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 q h4
  have N := I.num4 q h4
  by_cases hL : I.Locked q
  swap
  · have h := h.resolve_right hL
    obtain ⟨k, hk⟩ := card_pos.1 (by rw [hf.2.2.1]; omega : 0 < B.card)
    have := I.pair_adm q B hq k hk
    exact ⟨k, hk, h ▸ this.1, h ▸ this.2.2 hL⟩
  have hL' := hL.2
  have hlive := hq.2.1
  have fin : ∀ k ∈ B, I.Safe q {e, k} → ∃ k ∈ B, I.Adm q {e, k} ∧ I.phi q B < I.phi q {e, k} := fun k hk hs =>
    ⟨k, hk, I.safe_gt q B _ hf.1 hlive (I.sub2 q (mem_sdiff.1 he).1 (hf.2.1 hk)) hs⟩
  obtain ⟨heR, heB⟩ := mem_sdiff.1 he
  rcases hq.2.2 with ⟨hL, _⟩ | ⟨_, eB⟩ | ⟨_, eB, hv⟩ | ⟨_, eB⟩
  · exact absurd ‹I.Locked q› hL
  · rcases (I.mem_R q e).1 heR with rfl | rfl | rfl | rfl
    · exact fin (I.b q) (by simp [eB]) (I.safe_pair q h4 (I.aR q) (I.bR q) n1 (by omega))
    · exact absurd (by simp [eB]) heB
    · exact fin (I.b q) (by simp [eB]) (I.safe_pair q h4 (I.cR q) (I.bR q) n10 (by omega))
    · exact absurd (by simp [eB]) heB
  · rcases (I.mem_R q e).1 heR with rfl | rfl | rfl | rfl
    · exact fin (I.c q) (by simp [eB]) (I.safe_pair q h4 (I.aR q) (I.cR q) n2 (by omega))
    · exact fin (I.c q) (by simp [eB]) (I.safe_pair q h4 (I.bR q) (I.cR q) n4 (by omega))
    · exact absurd (by simp [eB]) heB
    · exact absurd (by simp [eB]) heB
  · rcases (I.mem_R q e).1 heR with rfl | rfl | rfl | rfl
    · exact absurd (by simp [eB]) heB
    · exact fin (I.a q) (by simp [eB]) (I.safe_pair q h4 (I.bR q) (I.aR q) n7 (by omega))
    · exact fin (I.a q) (by simp [eB]) (I.safe_pair q h4 (I.cR q) (I.aR q) n8 (by omega))
    · exact absurd (by simp [eB]) heB

/-- **pair holders, (a)**: a member of `Q` is free and has no needs, `t_q` is not in `J`, and `E_q ∩ J = ∅` if `q` is locked -/
theorem pair_J (P : State A G) (hP : I.Maximal P) (q : A) (hq : I.InQ P q) :
    I.Free P q ∧ (∀ g, ¬ I.IsEdge q (P q) {g}) ∧ I.tq P q ∉ J P ∧ (I.Locked q → Disjoint (I.E P q) (J P)) := by
  have hf := I.tab_facts q _ hq
  have hfree := I.free_of_card P q hf.2.2.1.ge
  have key : ∀ e ∈ I.R q \ P q, e ∈ J P → ¬ (e = I.topE q (P q) ∨ I.Locked q) := by
    intro e he heJ h
    obtain ⟨k, hk, ha, hphi⟩ := I.better_pair q _ hq e he h
    have := I.own_improvement P hP q hfree {e, k} ha card_le_two (by
      intro g hg
      rw [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      exacts [mem_union_right _ heJ, mem_union_left _ hk])
    omega
  refine ⟨hfree, fun g hg => ?_, fun h => key _ hf.2.2.2.2.1 h (Or.inl rfl), fun hL => ?_⟩
  · have := (I.tab_edge q _ _ hq).1 hg
    have h2 := hf.2.2.2.1
    rw [← this] at h2; simp at h2
  · exact disjoint_left.2 fun e he heJ => key e he heJ (Or.inr hL)

theorem child_top (P : State A G) (hP : I.Maximal P) (y q : A) (h : I.Child P y q) : I.tq P q ∈ P y :=
  (mem_union.1 (h.2 (I.tq_mem P q h.1))).resolve_right (I.pair_J P hP q h.1).2.2.1

/-- **pair holders, (c)**: parents are unique -/
theorem parent_unique (P : State A G) (hP : I.Maximal P) (y y' q : A) (h : I.Child P y q) (h' : I.Child P y' q) : y = y' :=
  I.unique_holder P hP.valid.toIsState (I.child_top P hP y q h) (I.child_top P hP y' q h')

theorem child_locked (P : State A G) (hP : I.Maximal P) (y q : A) (h : I.Child P y q) (hL : I.Locked q) (hc : (P y).card ≤ 2) :
    I.E P q = P y :=
  eq_of_subset_of_card_le (fun g hg => (mem_union.1 (h.2 hg)).resolve_right fun hJ =>
    disjoint_left.1 ((I.pair_J P hP q h.1).2.2.2 hL) hg hJ) (by rw [I.E_card P q h.1]; exact hc)

/-- **pair holders, (d)**: there is no cycle of children -/
theorem no_child_cycle (P : State A G) (hP : I.Maximal P) (q : A) : ¬ Relation.TransGen (I.Child P) q q := by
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
    exact ⟨y, hy, I.parent_unique P hP _ _ y (hparC y hy) hxy⟩
  have hinj : ∀ x ∈ W, ∀ y ∈ W, par x = par y → x = y := by
    have : Set.InjOn par (W : Set A) :=
      Finset.injOn_of_surjOn_of_card_le par (t := W) (fun y hy => hparW y hy)
        (fun y hy => by obtain ⟨z, hz, e⟩ := hsurj y hy; exact ⟨z, hz, e⟩) (le_refl _)
    exact fun x hx y hy e => this hx hy e
  have hQ : ∀ x ∈ W, I.InQ P x := fun x hx => (hparC x hx).1
  have hfree : ∀ x ∈ W, I.Free P x := fun x hx => (I.pair_J P hP x (hQ x hx)).1
  have hlz : ∀ P' : State A G, (∀ x, x ∉ W → P' x = P x) → ∀ i, I.Lazy P i → P' i ≠ {I.b i} := fun P' h i hi e => by
    rw [h i fun hW => I.lazy_not_Q P i hi (hQ i hW), hi.2] at e; exact I.K_ne_single i hi.1.1 _ e
  by_cases hall : ∀ x ∈ W, I.Locked x
  · -- all bases are handed on
    have hE : ∀ x ∈ W, I.E P x = P (par x) := fun x hx =>
      I.child_locked P hP _ x (hparC x hx) (hall x hx) (I.inQ_card P _ (hQ _ (hparW x hx))).le
    let P' : State A G := fun x => if x ∈ W then P (par x) else P x
    have e1 : ∀ x ∈ W, P' x = P (par x) := fun x hx => if_pos hx
    have e2 : ∀ x, x ∉ W → P' x = P x := fun x hx => if_neg hx
    have key : ∀ x ∈ W, I.Adm x (P' x) ∧ I.phi x (P x) < I.phi x (P' x) := by
      intro x hx
      have hf := I.tab_facts x _ (hQ x hx)
      rw [e1 x hx, ← hE x hx]
      exact I.safe_gt x _ _ hf.1 (hQ x hx).2.1 sdiff_subset hf.2.2.2.2.2.1
    have chW : ∀ i, P' i ≠ P i → i ∈ W := fun i hi => by by_contra h; exact hi (e2 i h)
    have adm' : ∀ i, I.Adm i (P' i) := fun i => by
      by_cases hi : i ∈ W
      · exact (key i hi).1
      · rw [e2 i hi]; exact hP.adm i
    refine hP.no_free_exchange I ⟨fun i => I.adm_sub i (adm' i), fun i j hij => ?_⟩ (fun i hi => hfree i (chW i hi)) (hlz P' e2) adm'
      (fun i => ?_) (fun i hi => ?_) q (key q hqW).2
    · by_cases hi : i ∈ W <;> by_cases hj : j ∈ W
      · rw [e1 i hi, e1 j hj]; exact hP.valid.disj _ _ fun e => hij (hinj i hi j hj e)
      · rw [e1 i hi, e2 j hj]; exact hP.valid.disj _ _ fun e => hj (e ▸ hparW i hi)
      · rw [e2 i hi, e1 j hj]; exact hP.valid.disj _ _ fun e => hi (e ▸ hparW j hj)
      · rw [e2 i hi, e2 j hj]; exact hP.valid.disj _ _ hij
    · by_cases hi : i ∈ W
      · exact (key i hi).2.le
      · rw [e2 i hi]
    · rw [e1 i (chW i hi)]; exact (I.inQ_card P _ (hQ _ (hparW i (chW i hi)))).le
  · push Not at hall
    obtain ⟨x₀, hx₀, hx₀L⟩ := hall
    -- `chi x` is the child of `x` in W, `k x` the good of `P x` that is kept
    choose! chi hchiW hchiC using hchi
    have hkeep : ∀ x ∈ W, ∃ k ∈ P x, k ≠ I.tq P (chi x) := by
      intro x hx
      have h2 := I.inQ_card P x (hQ x hx)
      have h3 := card_erase_of_mem (I.child_top P hP x _ (hchiC x hx))
      obtain ⟨k, hk⟩ := card_pos.1 (by rw [h3, h2]; omega : 0 < ((P x).erase (I.tq P (chi x))).card)
      exact ⟨k, mem_of_mem_erase hk, (mem_erase.1 hk).1⟩
    have : Nonempty G := ⟨I.a q⟩
    choose! k hkP hkne using hkeep
    let P' : State A G := fun x => if x ∈ W then {I.tq P x, k x} else P x
    have e1 : ∀ x ∈ W, P' x = {I.tq P x, k x} := fun x hx => if_pos hx
    have e2 : ∀ x, x ∉ W → P' x = P x := fun x hx => if_neg hx
    have key := fun x (hx : x ∈ W) => I.pair_adm x _ (hQ x hx) (k x) (hkP x hx)
    have chW : ∀ i, P' i ≠ P i → i ∈ W := fun i hi => by by_contra h; exact hi (e2 i h)
    -- where a new good comes from
    have src : ∀ x ∈ W, ∀ g ∈ P' x, (g = I.tq P x ∧ g ∈ P (par x)) ∨ (g = k x ∧ g ∈ P x) := by
      intro x hx g hg
      rw [e1 x hx, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact Or.inl ⟨rfl, I.child_top P hP _ x (hparC x hx)⟩
      · exact Or.inr ⟨rfl, hkP x hx⟩
    have chipar : ∀ x ∈ W, chi (par x) = x := fun x hx =>
      hinj _ (hchiW _ (hparW x hx)) x hx (I.parent_unique P hP _ _ _ (hparC _ (hchiW _ (hparW x hx))) (hchiC _ (hparW x hx)))
    have adm' : ∀ i, I.Adm i (P' i) := fun i => by
      by_cases hi : i ∈ W
      · rw [e1 i hi]; exact (key i hi).1
      · rw [e2 i hi]; exact hP.adm i
    refine hP.no_free_exchange I ⟨fun i => I.adm_sub i (adm' i), fun i j hij => ?_⟩ (fun i hi => hfree i (chW i hi)) (hlz P' e2) adm'
      (fun i => ?_) (fun i hi => ?_) x₀ (by rw [e1 x₀ hx₀]; exact (key x₀ hx₀).2.2 hx₀L)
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
      · rw [e1 i hi]; exact (key i hi).2.1
      · rw [e2 i hi]
    · rw [e1 i (chW i hi)]; exact card_le_two

/-! ### Zones -/

theorem mem_zone (P : State A G) (o : A) (g : G) : g ∈ I.zone P o ↔ ∃ x, I.Desc P o x ∧ g ∈ P x := by simp [zone]

theorem zone_disj_J (P : State A G) (o : A) : Disjoint (I.zone P o) (J P) := disjoint_left.2 fun g hg hgJ => by
  obtain ⟨x, _, hx⟩ := (I.mem_zone P o g).1 hg
  exact (mem_J P g).1 hgJ x hx

theorem desc_root (P : State A G) (m x : A) (h : I.Desc P m x) : x = m ∨ I.InQ P x := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨c, _, hc⟩
  exacts [Or.inl e, Or.inr hc.1]

theorem sub_zone (P : State A G) (m x : A) (h : I.Desc P m x) : P x ⊆ I.zone P m := fun g hg => (I.mem_zone P m g).2 ⟨x, h, hg⟩

/-- an agent has only one ancestor that is not a child -/
theorem root_unique (P : State A G) (hP : I.Maximal P) (o o' x : A) (h : I.Desc P o x) (h' : I.Desc P o' x) (ho : ∀ y, ¬ I.Child P y o)
    (ho' : ∀ y, ¬ I.Child P y o') : o = o' := by
  induction h with
  | refl =>
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨c, _, hc⟩
    exacts [e, absurd hc (ho c)]
  | tail h1 h2 ih =>
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨c, hc, hc'⟩
    · exact absurd (e ▸ h2) (ho' _)
    · rw [← I.parent_unique P hP _ _ _ h2 hc'] at hc; exact ih hc

/-- **zones** of different agents that are not children are disjoint -/
theorem zone_disj (P : State A G) (hP : I.Maximal P) (o o' : A) (h : ∀ y, ¬ I.Child P y o) (h' : ∀ y, ¬ I.Child P y o') (hne : o ≠ o') :
    Disjoint (I.zone P o) (I.zone P o') := disjoint_left.2 fun g hg hg' => by
  obtain ⟨x, hx, hgx⟩ := (I.mem_zone P o g).1 hg
  obtain ⟨y, hy, hgy⟩ := (I.mem_zone P o' g).1 hg'
  rw [← I.unique_holder P hP.valid.toIsState hgx hgy] at hy
  exact hne (I.root_unique P hP o o' x hx hy h h')

end Core
end EFX.K4
