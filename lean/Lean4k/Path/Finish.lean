import Lean4k.Path.Claims
/-! # Path: loading the lazy agents along one path, and the end of the proof -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- a loading in which all agents of `S` and all soft agents are loaded, with a **main agent** `v`: a lazy agent that is not loaded and that all released
agents reach -/
structure Main (P : State A G) (C : A → Option A) (s : A → A) (σ : A → Option (Arc A G)) (R : Finset A) (hb : A → Finset G) (v : A) : Prop extends
    I.Good P C s σ R hb where
  small : ∀ m, I.InS P m ∨ I.Soft P m → σ m ≠ none
  lazy : I.Lazy P v
  free : σ v = none
  reach : ∀ l ∈ R, I.Reach P s σ l v

section
variable {I} {P : State A G} {C : A → Option A} {s : A → A} {σ : A → Option (Arc A G)} {R : Finset A} {hb : A → Finset G} {v : A}

/-- the cost of a smallest arc of `v` can be held by agents in the zone of `v`, except for one good -/
theorem split_cost (hP : I.Maximal P) (v : A) (hv : I.Host P v) (α : Arc A G) (Y₀ : Finset G) (hD : α.D ⊆ Y₀) (hY₀ : Y₀ ⊆ J P)
    (hmin : ∀ β, I.IsArc P v β → β.D ⊆ Y₀ → α.D.card ≤ β.D.card) :
    ∃ Y ⊆ α.D, (α.D \ Y).card ≤ 1 ∧ ∃ hv : A → Finset G, (∀ i, hv i ⊆ Y) ∧ (∀ i j, i ≠ j → Disjoint (hv i) (hv j)) ∧ (∀ g ∈ Y, ∃ i, g ∈ hv i) ∧
      (∀ i, hv i ≠ ∅ → I.Desc P v i) ∧ ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P i ∪ hv i := by
  rcases α.D.eq_empty_or_nonempty with e | ⟨g, hg⟩
  · exact ⟨∅, empty_subset _, by simp [e], fun _ => ∅, by simp, by simp, by simp, by simp, fun i j T hij hE => by
      rw [union_empty]; exact hP.valid.v3 i j T hij hE⟩
  · have hc := card_erase_lt_of_mem hg
    obtain ⟨hv', h1, h2, h3, h4, h5⟩ := placement hP hv (α.D.erase g) ((erase_subset _ _).trans (hD.trans hY₀)) ∅ (by simp) fun β hβ hβD => by
      have := hmin β hβ (hβD.trans ((erase_subset _ _).trans hD))
      have := card_le_card hβD; omega
    refine ⟨_, erase_subset _ _, ?_, hv', h1, h2, h3, fun i hi => (h4 i hi).resolve_right (notMem_empty i), h5⟩
    refine (card_le_card (t := {g}) fun x hx => ?_).trans (by simp)
    rw [mem_sdiff, mem_erase] at hx
    rw [mem_singleton]; by_contra h; exact hx.2 ⟨h, hx.1⟩

/-- **one step on the path**: the main agent is loaded, an agent is released, and the walk leads to a new main agent -/
theorem Main.step (M : I.Main P C s σ R hb v) (hO : I.Optimal P C) (hns : ¬ I.HasSplit P) (hs : I.Succ P s) :
    ∃ σ' R' hb' v', I.Main P C s σ' R' hb' v' ∧ (univ.filter fun m => σ' m = none).card < (univ.filter fun m => σ m = none).card := by
  classical
  obtain ⟨⟨L, ac, H, com, sx⟩, small, lazy, h0, reach⟩ := M
  have hP := hO.maximal
  have hvU : I.InS P v ∨ I.InU P v := Or.inr (Or.inr lazy)
  have hh := I.host_of P v hvU
  have hvS : ¬ I.InS P v := fun h => by have := h.2.2.1; rw [lazy.2, I.K_card v lazy.1.1] at this; omega
  have hvs : ¬ I.Soft P v := fun h => I.K_ne_single v lazy.1.1 _ (lazy.2.symm.trans h.2.2)
  have hvR : v ∉ R := fun h => by obtain ⟨β, e, _⟩ := L.rel v h; rw [h0] at e; cases e
  have pJ : pile P hb ⊆ J P := filter_subset _ _
  -- a smallest arc
  obtain ⟨α, ha, hD, hmin⟩ : ∃ α, I.IsArc P v α ∧ α.D ⊆ pile P hb ∧ ∀ β, I.IsArc P v β → β.D ⊆ pile P hb → α.D.card ≤ β.D.card := by
    have hex : ∃ n, ∃ α, I.IsArc P v α ∧ α.D ⊆ pile P hb ∧ α.D.card = n := by
      obtain ⟨α, h1, h2, _⟩ := H.exists_arc hP hns v hvU h0 ∅ (by simp); exact ⟨_, α, h1, h2, rfl⟩
    obtain ⟨α, h1, h2, h3⟩ := Nat.find_spec hex
    exact ⟨α, h1, h2, fun β h4 h5 => h3 ▸ Nat.find_min' hex ⟨β, h4, h5, rfl⟩⟩
  have hl : I.Soft P α.x → σ α.x ≠ none := fun h => small _ (Or.inr h)
  have hdc := fun m β h e => H.pile_cost α.D hD m β h e
  have hm := L.meets ac H com hO hs v hvU α ha hD hl
  obtain ⟨L', ac'⟩ := L.add ac hP hs v α h0 hvU ha hm hl hdc fun l β h1 h2 => L.claims ac com hO hs v lazy h0 reach α ha hdc l β h1 h2
  have e0 : Function.update σ v (some α) v = some α := Function.update_self ..
  have e1 : ∀ m, m ≠ v → Function.update σ v (some α) m = σ m := fun m h => Function.update_of_ne h ..
  have old : ∀ m, σ m ≠ none → m ≠ v := fun m h e => h (e ▸ h0)
  have mono := fun a b h => reach_mono (I := I) (P := P) (s := s) v α h0 a b h
  set σ' := Function.update σ v (some α) with hσ
  have small' : ∀ m, I.InS P m ∨ I.Soft P m → σ' m ≠ none := fun m h => by rw [e1 m (old m (small m h))]; exact small m h
  have com' : I.Coms P C σ' R := fun u x h => ⟨by rw [e1 u (old u (by rw [(com u x h).1]; simp))]; exact (com u x h).1, (com u x h).2⟩
  have sx' : ∀ m β, σ' m = some β → I.InS P m → ¬ I.Soft P β.x := fun m β h hS => by
    rw [e1 m fun e => hvS (e ▸ hS)] at h; exact sx m β h hS
  -- the agent that is released
  obtain ⟨m, μ, em, hz, hlm, hrm⟩ := L'.leg ac' hP hs (fun m h => small' m (Or.inl h)) sx' v (by rw [e0]; simp)
  have hvne : ∀ l ∈ R, l ≠ v := fun l h e => hvR (e ▸ h)
  have back : ∀ l ∈ R, ¬ I.Reach P s σ' m l := fun l hl hr => by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 (mono l v (reach l hl)) with e | h
    · exact hvne l hl e.symm
    · exact ac' l (h.trans_left (hrm.trans hr))
  have hmR : m ∉ R := fun h => back m h .refl
  have hmm : m = v ∨ I.InS P m ∨ I.Soft P m := by
    rcases hlm with h | h
    · exact Or.inr (Or.inl h)
    · rcases Relation.ReflTransGen.cases_tail h with e | ⟨_, _, _, _, _, h⟩
      exacts [Or.inl e, Or.inr (Or.inr h)]
  have hCm : C m = none := by
    by_contra h
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
    have hlz := (hO.csys.com m x hx).1
    rcases hmm with e | h | h
    · have := (com m x hx).1; rw [e, h0] at this; cases this
    · have := h.2.2.1; rw [hlz.2, I.K_card m hlz.1.1] at this; omega
    · exact I.K_ne_single m hlz.1.1 _ (hlz.2.symm.trans h.2.2)
  have hbn := L'.b_notin ac' com' hO hs small' m μ em hz hmR hCm fun l hl hr => back l hl (.head (.load m μ em) hr)
  -- the new main agent
  obtain ⟨v', hrv, hU', h0'⟩ := L'.end ac' hP hs (fun m h => small' m (Or.inl h)) m (Or.inl (by rw [em]; simp))
  have hhm := I.host_of P m (L'.host m μ em)
  obtain ⟨_, k, hk, hkT⟩ := I.arc_zu P hP m hhm μ (L'.arc m μ em) hz.1
  have L'' : I.Load P σ' (insert m R) := by
    refine ⟨L'.host, L'.arc, L'.meet, L'.land, fun a b β γ h h1 h2 => L'.cost a b β γ h (fun h => h1 (mem_insert_of_mem h)) fun h => h2 (mem_insert_of_mem h),
      fun l hl => ?_, fun l y β γ hl hy e e' => ?_⟩
    · rcases mem_insert.1 hl with rfl | hl
      · exact ⟨μ, em, hz, hbn, hlm.imp id fun h => ⟨v, lazy, by rw [e0]; simp, h⟩⟩
      · exact L'.rel l hl
    · rw [mem_insert, not_or] at hy
      rcases mem_insert.1 hl with rfl | hl
      · rw [em] at e; cases e
        exact fun hss => disjoint_left.1 (L'.apart hP l y _ _ (Ne.symm hy.1) hmR hy.2 em e') hkT (hss.1 hk)
      · exact L'.noK l y β γ hl hy.2 e e'
  have com'' : I.Coms P C σ' (insert m R) := fun u x h => ⟨(com' u x h).1, fun hu => by
    rcases mem_insert.1 hu with e | hu
    · rw [e, hCm] at h; cases h
    · exact (com' u x h).2 hu⟩
  -- the held goods
  have H' : ∃ hb', I.Hold P σ' (insert m R) hb' := by
    have cov : ∀ y β, σ' y = some β → y ∉ insert m R → y ≠ v → σ y = some β ∧ y ∉ R := fun y β e hy hyv =>
      ⟨by rwa [e1 y hyv] at e, fun h => hy (mem_insert_of_mem h)⟩
    have unl : ∀ y, σ' y = none → y ≠ v ∧ σ y = none := fun y h => by
      have : y ≠ v := fun e => by rw [e, e0] at h; cases h
      exact ⟨this, by rwa [e1 y this] at h⟩
    have nsv : ∀ y, I.InS P y ∨ I.Soft P y → y ≠ v := fun y h e => h.elim (fun h => hvS (e ▸ h)) fun h => hvs (e ▸ h)
    by_cases hmv : m = v
    · refine ⟨hb, H.sub, H.disj, H.ok, fun y β e hy => ?_, fun y hy h => H.zone y hy (unl y h).2, fun y β e hy h => ?_⟩
      · have := cov y β e hy fun h => hy (by rw [h, hmv]; exact mem_insert_self ..)
        exact H.cov y β this.1 this.2
      · have := cov y β e hy (nsv y h)
        exact H.own y β this.1 this.2 h
    · have hms := hmm.resolve_left hmv
      have hmc : (P m).card ≤ 1 := hms.elim (·.2.2.1) fun h => by rw [h.2.2]; simp
      obtain ⟨Y, hYD, hY1, hw, w1, w2, w3, w4, w5⟩ := split_cost hP v hh α (pile P hb) hD pJ hmin
      have em' : σ m = some μ := by rwa [e1 m hmv] at em
      have hbz : ∀ i, hw i ≠ ∅ → hb i = ∅ := fun i h => H.zone v hvU h0 i (w4 i h)
      have hwm : hw m = ∅ := by
        by_contra h; exact hmv (I.root_unique P hP m v m .refl (w4 m h) (I.not_child P m (L'.host m μ em)) (I.not_child P v hvU))
      have dD : ∀ i, Disjoint α.D (hb i) := fun i => disjoint_left.2 fun g h h' => ((mem_pile ..).1 (hD h)).2 i h'
      have ev : ∀ i, i ≠ m → (if i = m then α.D \ Y else hb i ∪ hw i) = hb i ∪ hw i := fun i h => if_neg h
      refine ⟨fun i => if i = m then α.D \ Y else hb i ∪ hw i, fun i => ?_, fun i j hij => ?_, fun i j T hij hE => ?_, fun y β e hy g hg => ?_,
        fun y hy h i hi => ?_, fun y β e hy h => ?_⟩ <;> try dsimp only
      · split_ifs
        · exact sdiff_subset.trans (hD.trans pJ)
        · exact union_subset (H.sub i) ((w1 i).trans (hYD.trans (hD.trans pJ)))
      · have key : ∀ j, Disjoint (α.D \ Y) (hb j ∪ hw j) := fun j => disjoint_union_right.2
          ⟨disjoint_of_subset_left sdiff_subset (dD j), disjoint_of_subset_right (w1 j) sdiff_disjoint⟩
        split_ifs with h1 h2 h2
        · exact absurd (h1.trans h2.symm) hij
        · exact key j
        · exact (key i).symm
        · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
          have h3 : ∀ i j, Disjoint (hb i) (hw j) := fun i j => (disjoint_of_subset_left ((w1 j).trans hYD) (dD i)).symm
          exact ⟨⟨H.disj i j hij, h3 i j⟩, (h3 j i).symm, w2 i j hij⟩
      · split_ifs with h1
        · subst h1
          refine I.small_ok P _ ((card_union_le _ _).trans (by omega)) (fun x hx => ?_) j T hE
          exact I.not_needed P hP.valid i hhm.1 x (union_subset_union_right (sdiff_subset.trans (hD.trans pJ)) hx)
        · by_cases h2 : hw i = ∅
          · rw [h2, union_empty]; exact H.ok i j T hij hE
          · rw [hbz i h2, empty_union]; exact w5 i j T hij hE
      · by_cases hyv : y = v
        · rw [hyv, e0] at e; cases e
          by_cases hgY : g ∈ Y
          · obtain ⟨i, hi⟩ := w3 g hgY
            have him : i ≠ m := fun h => by rw [h, hwm] at hi; exact notMem_empty _ hi
            exact ⟨i, by rw [ev i him]; exact mem_union_right _ hi⟩
          · exact ⟨m, by rw [if_pos rfl]; exact mem_sdiff.2 ⟨hg, hgY⟩⟩
        · obtain ⟨e2, hyR⟩ := cov y β e hy hyv
          obtain ⟨i, hi⟩ := H.cov y β e2 hyR g hg
          have him : i ≠ m := fun h => disjoint_left.1 (L.cost m y μ β (fun h => hy (h ▸ mem_insert_self ..)) hmR hyR em' e2) (H.own m μ em' hmR hms (h ▸ hi)) hg
          exact ⟨i, by rw [ev i him]; exact mem_union_left _ hi⟩
      · obtain ⟨hyv, h2⟩ := unl y h
        have hhy := I.not_child P y hy
        have him : i ≠ m := fun h3 => by
          have := I.root_unique P hP y m i hi (h3 ▸ .refl) hhy (I.not_child P m (L'.host m μ em))
          rw [this, em'] at h2; cases h2
        rw [ev i him, H.zone y hy h2 i hi, empty_union]
        by_contra h3
        exact hyv (I.root_unique P hP y v i hi (w4 i h3) hhy (I.not_child P v hvU))
      · obtain ⟨e2, hyR⟩ := cov y β e hy (nsv y h)
        have hhy := I.not_child P y (L.host y β e2)
        have : hw y = ∅ := by
          by_contra h3; exact nsv y h (I.root_unique P hP y v y .refl (w4 y h3) hhy (I.not_child P v hvU))
        rw [ev y fun h => hy (h ▸ mem_insert_self ..), this, union_empty]
        exact H.own y β e2 hyR h
  obtain ⟨hb', H'⟩ := H'
  refine ⟨σ', insert m R, hb', v', ⟨⟨L'', ac', H', com'', sx'⟩, small', hU'.resolve_left fun h => small' v' (Or.inr h) h0', h0', fun l hl => ?_⟩, ?_⟩
  · rcases mem_insert.1 hl with rfl | hl
    · exact hrv
    · exact (mono l v (reach l hl)).trans (hrm.trans hrv)
  · refine card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hy ⊢
      rwa [e1 y fun e => by rw [e, e0] at hy; cases hy] at hy
    · have := hsub (mem_filter.2 ⟨mem_univ v, h0⟩)
      simp only [mem_filter, mem_univ, true_and, e0] at this; cases this
end

/-- if there is no valid split, then there is no main agent -/
theorem no_main (P : State A G) (C : A → Option A) (hO : I.Optimal P C) (hns : ¬ I.HasSplit P) (s : A → A) (hs : I.Succ P s) :
    ∀ n σ R hb v, I.Main P C s σ R hb v → (univ.filter fun m => σ m = none).card = n → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro σ R hb v M hn
    obtain ⟨σ', R', hb', v', M', hlt⟩ := M.step hO hns hs
    exact ih _ (hn ▸ hlt) σ' R' hb' v' M' rfl

/-- if all live agents are in `Q`, then there is a valid split -/
theorem split_Q [Nonempty A] (P : State A G) (hP : I.Maximal P) (h : ∀ x, I.Live P x → I.InQ P x) : I.HasSplit P := by
  classical
  by_cases hq : ∃ q, I.InQ P q
  · obtain ⟨q, hq⟩ := hq
    have hc := I.inQ_card P q hq
    have hm : I.Host P q := ⟨I.free_of_card P q hc.ge, hc.le, I.no_child_cycle P hP q⟩
    obtain ⟨hw, h1, h2, h3, _, h5⟩ := placement hP hm (J P) subset_rfl ∅ (by simp) fun α ha _ => by
      have hl : I.Live P α.x := fun hs => I.no_edge_safe _ _ _ hs (I.arc_two P hP q hm α ha).1
      exact absurd (h _ hl) ha.2.1
    exact I.split_of P hP.valid.toIsState hw h2 h1 h3 h5
  · push Not at hq
    have hs : ∀ x T, ¬ I.IsEdge x (P x) T := fun x T hE => hq x (h x fun hs => I.no_edge_safe _ _ _ hs hE)
    obtain ⟨i₀⟩ := ‹Nonempty A›
    refine I.split_of P hP.valid.toIsState (fun i => if i = i₀ then J P else ∅) (fun i j hij => ?_) (fun i => ?_) (fun g hg => ⟨i₀, by simpa using hg⟩)
      fun i j T _ hE => absurd hE (hs j T)
    · split_ifs with h1 h2
      exacts [absurd (h1.trans h2.symm) hij, disjoint_empty_right _, disjoint_empty_left _, disjoint_empty_left _]
    · split_ifs; exacts [subset_rfl, empty_subset _]

/-- **a pair without an improvement has a valid split** -/
theorem optimal_split [Nonempty A] (P : State A G) (C : A → Option A) (hO : I.Optimal P C) : I.HasSplit P := by
  by_contra hns
  have hP := hO.maximal
  obtain ⟨s, hs⟩ := I.exists_succ P
  obtain ⟨σ, hb, g, small⟩ := I.small_load P C hO hns s hs
  have go : ∀ v, I.InU P v → σ v = none → False := fun v hU h0 =>
    I.no_main P C hO hns s hs _ σ ∅ hb v ⟨g, small, hU.resolve_left fun h => small v (Or.inr h) h0, h0, by simp⟩ rfl
  have act : ∀ y, ¬ I.Act P σ y := fun y h => by
    obtain ⟨e, _, h1, h2⟩ := g.L.end g.ac hP hs (fun m h => small m (Or.inl h)) y h
    exact go e h1 h2
  refine hns (I.split_Q P hP fun x hx => ?_)
  rcases I.live_cases P hP.toRegular x hx with h | h | h | h
  · exact absurd (Or.inr h) (act x)
  · exact absurd (Or.inl (small x (Or.inl h))) (act x)
  · exact (go x h (by by_contra h'; exact act x (Or.inl h'))).elim
  · exact h

end Core
end EFX.K4
