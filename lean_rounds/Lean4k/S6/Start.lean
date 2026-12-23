import Lean4k.S7.L7_8
import Lean4k.S5.L5_3
/-! # Two facts for the path: a start at a lazy node, and the goods held for an option of an agent of S -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the start alone, for a lazy uncommitted node: `Λ` falls and the commits stay, so it is an improvement -/
theorem start_lazy (P : State A G) (C : A → Option A) (h : I.Optimal P C) (w p : A) (hw : I.ZU P w) (hp : I.Lazy P p)
    (ha : I.a p = I.a w) (hC : C p = none) (hb : I.b w ∈ I.GJ P C) (g₀ : G) (hg₀ : g₀ ∈ I.K w)
    (hgl : g₀ ∈ I.GJ P C ∨ (∃ u, I.InU P u ∧ C u = none ∧ g₀ ∈ I.zone P u) ∨ ∃ r, I.InS P r ∧ g₀ ∈ I.zone P r) : False := by
  classical
  have hP : I.Max2 P := Optimal.max2 I h
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  have hzw := hw.1
  have hpU : I.InU P p := Or.inr hp
  have hpf := I.inU_facts P p hpU
  have hbJ : I.b w ∈ J P := (mem_sdiff.1 hb).1
  have hbP : ∀ y, I.b w ∉ P y := fun y => (mem_J P _).1 hbJ y
  have hpw : p ≠ w := fun e => (I.zt_facts' P w hzw).1 (e ▸ hpU)
  have haw : I.a w ∈ P w := by rw [hzw.2]; exact mem_singleton_self _
  let P' : State A G := Function.update (Function.update P w {I.b w}) p {I.a w}
  have ep : P' p = {I.a w} := Function.update_self ..
  have ew : P' w = {I.b w} := by
    simp only [P', Function.update_of_ne hpw.symm, Function.update_self]
  have eo : ∀ m, m ≠ p → m ≠ w → P' m = P m := fun m h1 h2 => by
    simp only [P', Function.update_of_ne h1, Function.update_of_ne h2]
  have cs : ∀ m, m = p ∨ m = w ∨ (m ≠ p ∧ m ≠ w ∧ P' m = P m) := fun m => by
    by_cases h1 : m = p
    · exact Or.inl h1
    · by_cases h2 : m = w
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨h1, h2, eo m h1 h2⟩)
  have mv : ∀ m, P' m ≠ P m → m = p ∨ m = w := fun m hm => by
    rcases cs m with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h.2.2 hm]
  have c1 : ∀ m, P' m ≠ P m → (P' m).card = 1 := fun m hm => by
    rcases mv m hm with rfl | rfl
    · rw [ep]; simp
    · rw [ew]; simp
  have hpZ : ¬ I.Zt P p := fun h => (I.zt_facts' P p h).1 hpU
  have hst : I.IsState P' := by
    have k1 : ∀ m, m ≠ w → Disjoint {I.a w} (P m) := fun m hm => by
      rw [disjoint_singleton_left]; exact fun h => hm (uh h haw)
    have k2 : ∀ m, Disjoint {I.b w} (P m) := fun m => by rw [disjoint_singleton_left]; exact hbP m
    have k3 : Disjoint ({I.a w} : Finset G) {I.b w} := by rw [disjoint_singleton]; exact I.ne_ab w
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rcases cs i with rfl | rfl | ⟨_, _, e⟩
      · rw [ep, ← ha]; exact I.sub1 _ (I.aR _)
      · rw [ew]; exact I.sub1 _ (I.bR _)
      · rw [e]; exact hP.valid.sub i
    · rcases cs i with rfl | rfl | ⟨_, h2, e⟩ <;> rcases cs j with rfl | rfl | ⟨_, h2', e'⟩
      · exact absurd rfl hij
      · rw [ep, ew]; exact k3
      · rw [ep, e']; exact k1 j h2'
      · rw [ep, ew]; exact k3.symm
      · exact absurd rfl hij
      · rw [ew, e']; exact k2 j
      · rw [ep, e]; exact (k1 i h2).symm
      · rw [ew, e]; exact (k2 i).symm
      · rw [e, e']; exact hP.valid.disj i j hij
  have nob : ∀ y, I.Zt P y → P' y = {I.b y} → y = w := fun y hz e => by
    rcases cs y with rfl | rfl | ⟨_, _, e'⟩
    · exact absurd hz hpZ
    · rfl
    · rw [e', hz.2] at e; exact absurd (singleton_injective e) (I.ne_ab y)
  have hgl' : g₀ ∈ J P ∨ ∃ i, g₀ ∈ P i ∧ (P i).card ≤ 2 := by
    rcases hgl with h | ⟨r, hr, _, h⟩ | ⟨r, hr, h⟩
    · exact Or.inl (mem_sdiff.1 h).1
    · obtain ⟨m, hm, hgm⟩ := (I.mem_zone P r g₀).1 h
      refine Or.inr ⟨m, hgm, ?_⟩
      rcases Frame.desc_cases hm with rfl | hq
      · exact (I.inU_card P m hr).2
      · exact (I.inQ_card P m hq.1).le
    · obtain ⟨m, hm, hgm⟩ := (I.mem_zone P r g₀).1 h
      refine Or.inr ⟨m, hgm, ?_⟩
      rcases Frame.desc_cases hm with rfl | hq
      · rw [hr.2.2.1]; omega
      · exact (I.inQ_card P m hq.1).le
  have hE : I.Exch P P' := by
    refine ⟨hst, fun m => ?_, fun g hg => ?_, fun m hm h2 => ?_, fun m hm h3 => ?_, fun z hz _ hne => ?_, fun y hz e => ?_⟩
    · rcases cs m with rfl | rfl | ⟨_, _, e⟩
      · exact .edge ((hpf.2.2.2.2 _).2 (by rw [ep, ha]))
      · exact .fall p hzw ew hpf.2.2.1 ha ep
      · exact .same e
    · by_contra hl
      unfold Loose at hl; push Not at hl
      have : ∃ i, g ∈ P i := by by_contra h; push Not at h; exact hl.1 ((mem_J P g).2 h)
      obtain ⟨i, hi⟩ := this
      rcases cs i with rfl | rfl | ⟨_, _, e⟩
      · exact hl.2 _ hpf.2.1 hi
      · rw [hzw.2] at hi; exact (mem_J P' g).1 hg p (by rw [ep]; exact hi)
      · exact (mem_J P' g).1 hg i (e ▸ hi)
    · have := c1 m hm; omega
    · have := c1 m hm; omega
    · rcases mv z hne with rfl | rfl
      · exact absurd hz hpZ
      · exact ⟨p, hpf.2.2.1, ha, ep⟩
    · obtain rfl := nob y hz e
      exact ⟨g₀, hg₀, hgl'⟩
  have hTT : I.TT P' := I.lemma5_6 P P' hP hE fun m _ hne h3 _ _ => by have := c1 m hne; omega
  have hiii : ∀ y, I.InH P y → P' y ≠ {I.a y} := fun y hy e => by
    have hQ := I.inH_Q P y hy
    rcases cs y with rfl | rfl | ⟨_, _, e'⟩
    · exact I.inU_not_Q P _ hpU hQ
    · exact (I.zt_facts' P _ hzw).2.1 hQ
    · have := I.inQ_card P y hQ; rw [← e', e] at this; simp at this
  have h1 := I.Phi_le P P' hP.toTT hE
  have h2 := I.Sig_le P P' hP.toTT hE hiii
  have h3 := hP.max P' hTT
  have hSig : I.Sig P = I.Sig P' := by unfold Better2 at h3; omega
  have hPhi : I.Phi P = I.Phi P' := I.Phi_eq P P' hP.toTT hE hiii hSig
  have fw : ∀ y, I.Zt P y → P' y ≠ P y → y = w := fun y hz hne => (mv y hne).resolve_left fun e => hpZ (e ▸ hz)
  have hzP : ∀ y, I.Falls P P' y → y = w := fun y hy => fw y hy.1 fun e => by
    rcases hy.2 with h' | h' <;> rw [e, hy.1.2] at h'
    · exact I.ne_ab y (singleton_injective h')
    · exact I.K_ne_single y hy.1.1.1 _ h'.symm
  have hiiH : ∀ y k, I.InH P y → k ∈ P y → P' y ≠ {I.tq P y, k} := fun y k hy _ e => by
    have hQ := I.inH_Q P y hy
    rcases cs y with rfl | rfl | ⟨_, _, e'⟩
    · exact I.inU_not_Q P _ hpU hQ
    · exact (I.zt_facts' P _ hzw).2.1 hQ
    · exact (mem_sdiff.1 (I.tq_mem P y hQ)).2 (by rw [← e', e]; exact mem_insert_self _ _)
  have hcs := (I.lemma7_8 P P' C hP hTT h.csys hSig hE hiii hiiH
    (fun y hy hne => by
      exfalso
      rcases mv y hne with rfl | rfl
      · exact I.inU_not_Q P _ hpU hy.1
      · exact (I.zt_facts' P _ hzw).2.1 hy.1)
    (fun y g hf hz hne _ => by
      exfalso
      rcases mv y hne with rfl | rfl
      exacts [hpf.2.1 hf, hz hw])
    (fun y hy => by
      obtain rfl := hzP y hy
      refine ⟨hw.2, fun g hg => Or.inl ?_⟩
      rw [ew, mem_singleton] at hg; rw [hg]; exact hbJ)
    (fun y hz e => by
      obtain rfl := nob y hz e
      exact ⟨g₀, hg₀, hgl⟩)
    (fun u hu => by
      by_contra hne
      rcases mv u hne with rfl | rfl
      · rw [hC] at hu; simp at hu
      · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hu
        exact (I.zt_facts' P _ hzw).1 (Or.inr (h.csys.com _ _ hx).1))
    (fun g hg => by
      have hgJ : g ∈ J P := by
        simp only [comGoods, mem_filter, mem_univ, true_and] at hg
        obtain ⟨u, x, hx, hg⟩ := hg
        exact (Frame.commit_facts hP u x (h.csys.com _ _ hx)).2.2.1 hg
      refine (mem_J P' g).2 fun i hi => ?_
      rcases cs i with rfl | rfl | ⟨_, _, e⟩
      · rw [ep, mem_singleton] at hi; exact (mem_J P g).1 hgJ w (hi ▸ haw)
      · rw [ew, mem_singleton] at hi; exact (mem_sdiff.1 hb).2 (hi ▸ hg)
      · exact (mem_J P g).1 hgJ i (e ▸ hi))).2
  refine h.max P' C hTT hcs (Or.inr ⟨hPhi, hSig, Or.inr ⟨rfl, ?_⟩⟩)
  unfold Lam
  refine card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
  · simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rcases cs i with rfl | rfl | ⟨_, _, e⟩
    · exact hp
    · exact absurd (hi.2.symm.trans ew) (I.K_ne_single _ hi.1.1 _)
    · exact ⟨hi.1, e ▸ hi.2⟩
  · have := hsub (mem_filter.2 ⟨mem_univ p, hp⟩)
    simp only [mem_filter, mem_univ, true_and] at this
    exact I.K_ne_single _ this.1.1 _ (this.2.symm.trans ep)

/-- the base of an agent `r` of `S` together with the cost of its option strictly contains no edge of another agent -/
theorem option_bundle (P : State A G) (hP : I.Max2 P) (r : A) (hr : I.InS P r) (α : Arc A G) (hα : I.IsOption P r α) (j : A) (T : Finset G)
    (hj : r ≠ j) (hE : I.IsEdge j (P j) T) : ¬ T ⊂ P r ∪ α.D := by
  rcases hα.2.2 with ⟨_, hcl⟩ | ⟨q, _, _, _, _, k, hk, g, hg, hT⟩
  · rw [I.cend_one P hP r hr.2.2.1] at hcl
    have hsub : P r ∪ α.D ⊆ α.T := by
      obtain ⟨u, hu⟩ := card_eq_one.1 hr.2.2.1
      have : u ∈ α.T := by
        by_contra hn
        have hTJ : α.T ⊆ J P := fun g hg => (mem_union.1 (hcl.2.2.1 hg)).resolve_left fun h' => by
          rw [hu, mem_singleton] at h'; exact hn (h' ▸ hg)
        obtain ⟨i, hi, hK⟩ := I.lemma4_3 P hP _ _ hcl.2.1 hTJ
        refine hcl.2.2.2 i _ (fun e => hr.2.2.2 (e ▸ hi)) ?_ hK
        rw [hi.2.2]; exact (I.edge_b i hi.1.1 _).2 (Or.inr ⟨rfl, Or.inl hi.1⟩)
      rw [hu, hα.2.1]
      exact union_subset (singleton_subset_iff.2 this) inter_subset_left
    exact fun h => hcl.2.2.2 j T hj.symm hE (lt_of_lt_of_le h hsub)
  · have hD : α.D ⊆ {g} := by
      rw [hα.2.1, hT]; intro z hz
      obtain ⟨h1, h2⟩ := mem_inter.1 hz
      rw [mem_insert] at h1
      exact h1.resolve_left fun e => (mem_J P z).1 h2 q (e ▸ hk)
    refine I.small_ok P _ ?_ (fun g' hg' => ?_) j T hE
    · have := card_union_le (P r) α.D; have := card_le_card hD; rw [card_singleton] at this; have := hr.2.2.1; omega
    · refine I.loose_not_needed P hP.valid g' ((mem_union.1 hg').elim (fun h => Or.inr ⟨r, hr.1, h⟩) fun h => Or.inl ?_)
      rw [hα.2.1] at h; exact (mem_inter.1 h).2

/-- a commit is an option -/
theorem commit_option (P : State A G) (hP : I.Max2 P) (u x : A) (h : I.IsCommit P u x) : I.IsOption P u ⟨x, I.T3 x, [], I.cst P u x⟩ := by
  have hf := Frame.commit_facts hP u x h
  refine ⟨fun hq => (I.lemma4_4a P hP x hq.1).1 hf.1, ?_, Or.inl ⟨rfl, h.2.1⟩⟩
  ext g
  refine ⟨fun hg => mem_inter.2 ⟨(mem_sdiff.1 hg).1, hf.2.2.1 hg⟩, fun hg => ?_⟩
  obtain ⟨h1, h2⟩ := mem_inter.1 hg
  exact mem_sdiff.2 ⟨h1, (mem_J P g).1 h2 _⟩

end Core
end EFX.K4
