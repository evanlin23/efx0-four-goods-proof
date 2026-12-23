import Lean4k.S6.Improve
/-! # 7.8, second half: moves of members of U and of agents z_t keep Q, H and the commits -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the moves that are left in 7.8 when Φ and Σ are equal -/
structure Quiet (P P' : State A G) (C : A → Option A) : Prop where
  mv : ∀ m, P' m ≠ P m → (I.InU P m ∧ (P' m = {I.a m} ∨ P' m = {I.b m} ∨ P' m = I.K m)) ∨ (I.ZU P m ∧ (P' m = {I.b m} ∨ P' m = I.K m))
  com : ∀ u, (C u).isSome → P' u = P u
  cg : I.comGoods P C ⊆ J P'
  src : ∀ f, I.ZU P f → P' f ≠ P f → ∀ g ∈ P' f, g ∈ J P ∨ ∃ j, I.Free P j ∧ g ∈ P j ∧ P' j ≠ P j
  kb : ∀ f, I.ZU P f → P' f = {I.b f} → ∃ g ∈ I.K f, g ∈ I.GJ P C ∨ (∃ u, I.InU P u ∧ C u = none ∧ g ∈ I.zone P u) ∨
    ∃ r, I.InS P r ∧ g ∈ I.zone P r

section
variable {P P' : State A G} {C : A → Option A} (hP : I.Max2 P) (hP' : I.TT P') (hC : I.CSys P C) (h : I.Quiet P P' C)
include hP h

theorem Quiet.mild (m : A) (hm : P' m ≠ P m) : I.Mild m ∧ I.IsEdge m {I.b m} {I.a m} ∧ I.Needed P (I.a m) := by
  have hm' : I.Mild m ∧ I.Needed P (I.a m) := by
    rcases h.mv m hm with ⟨hU, _⟩ | ⟨⟨hz, u, hu, ha⟩, _⟩
    · have := I.inU_facts P m hU; exact ⟨this.1, m, I.need_a m _ this.2.2.1.2⟩
    · exact ⟨hz.1, u, ha ▸ I.need_a u _ (I.inU_facts P u hu).2.2.1.2⟩
  exact ⟨hm'.1, I.need_a m _ (by rw [val_single]; exact I.hab m), hm'.2⟩

/-- there are no new needs -/
theorem Quiet.need (g : G) (hg : I.Needed P' g) : I.Needed P g := by
  obtain ⟨y, hy⟩ := hg
  by_cases e : P' y = P y
  · exact ⟨y, e ▸ hy⟩
  have hm := h.mild I hP y e
  have key : (P' y = {I.b y} ∨ P' y = I.K y) → I.Needed P g := by
    rintro (e' | e') <;> rw [e'] at hy
    · rcases (I.edge_b y hm.1.1 _).1 hy with h' | h'
      · rw [singleton_injective h']; exact hm.2.2
      · exact absurd h'.1.symm (I.K_ne_single y hm.1.1 g)
    · rw [singleton_injective ((I.edge_lazy y hm.1 _).1 hy)]; exact hm.2.2
  rcases h.mv y e with ⟨_, e' | e'⟩ | ⟨_, e'⟩
  · rw [e'] at hy; exact absurd hy (I.no_need_a y g)
  · exact key e'
  · exact key e'

theorem Quiet.unmoved_Q (q : A) (hq : I.InQ P q) : P' q = P q := by
  by_contra e
  rcases h.mv q e with ⟨hU, _⟩ | ⟨hz, _⟩
  · exact I.inU_not_Q P q hU hq
  · exact (I.zt_facts' P q hz.1).2.1 hq

theorem Quiet.Q (q : A) : I.InQ P q ↔ I.InQ P' q := by
  constructor
  · intro hq; unfold InQ; rw [h.unmoved_Q I hP q hq]; exact hq
  · intro hq
    by_contra hn
    have e : P' q ≠ P q := fun e => hn (by unfold InQ at hq ⊢; rwa [e] at hq)
    have hm := (h.mild I hP q e).1
    have hc := I.inQ_card P' q hq
    have : P' q = {I.a q} ∨ P' q = {I.b q} ∨ P' q = I.K q := by
      rcases h.mv q e with ⟨_, h'⟩ | ⟨_, h'⟩
      · exact h'
      · exact Or.inr h'
    rcases this with h' | h' | h'
    · rw [h'] at hc; simp at hc
    · rw [h'] at hc; simp at hc
    · exact I.lazy_not_Q P' q ⟨hm, h'⟩ hq

/-- the hard edges that are bases of members of `Q` stay -/
theorem Quiet.hard (q x : A) (hq : I.InQ P q) : I.Hard P x (P q) ↔ I.Hard P' x (P q) := by
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  have hc := I.inQ_card P q hq
  have hqm := h.unmoved_Q I hP q hq
  by_cases e : P' x = P x
  · have : I.Soft P x ↔ I.Soft P' x ∨ (I.Soft P x ∧ ¬ I.Soft P' x) := by
      constructor
      · intro hs; by_cases h' : I.Soft P' x
        · exact Or.inl h'
        · exact Or.inr ⟨hs, h'⟩
      · rintro (hs | hs)
        · refine ⟨hs.1, fun ⟨g, hg, hn⟩ => ?_, e ▸ hs.2.2⟩
          -- `b_x` is needed in `P` but not in `P'`
          have hfr := hs.2.1
          obtain ⟨y, hy⟩ := hn
          by_cases e' : P' y = P y
          · exact hfr ⟨g, e.trans hg, y, by rw [e']; exact hy⟩
          · have hmy := h.mild I hP y e'
            have hga : g = I.a y := by
              rcases h.mv y e' with ⟨hU, _⟩ | ⟨hz, _⟩
              · exact singleton_injective ((((I.inU_facts P y hU).2.2.2.2 _).1 ⟨hy, fun h' => I.K_ne_single y h'.1.1.1 g h'.2.symm⟩))
              · rw [hz.1.2] at hy; exact absurd hy (I.no_need_a y g)
            -- then `x` holds the top of a mild agent `y` of `U`, so `x` is `z_t`, but `P x = {b_x}`
            rcases h.mv y e' with ⟨hU, _⟩ | ⟨hz, _⟩
            · obtain ⟨z, hz, haz⟩ := hP.top y (I.inU_facts P y hU).2.2.1
              have : z = x := uh (g := g) (by rw [hz.2, haz, hga]; exact mem_singleton_self _) (by rw [hg]; exact mem_singleton_self _)
              subst this
              have := hz.2.symm.trans (e ▸ hs.2.2); exact I.ne_ab z (singleton_injective this)
            · rw [hz.1.2] at hy; exact I.no_need_a y g hy
        · exact hs.1
    unfold Hard
    rw [e]
    have hs2 : I.Soft P x → I.Soft P' x := fun hs => ⟨hs.1, fun ⟨g, hg, hn⟩ => hs.2.1 ⟨g, e ▸ hg, h.need I hP g hn⟩, e ▸ hs.2.2⟩
    have hs1 : I.Soft P' x → I.Soft P x := fun hs => this.2 (Or.inl hs)
    exact ⟨fun h => ⟨h.1, fun h' => h.2 ⟨hs1 h'.1, h'.2⟩⟩, fun h => ⟨h.1, fun h' => h.2 ⟨hs2 h'.1, h'.2⟩⟩⟩
  have hm := h.mild I hP x e
  have hxq : x ≠ q := fun e' => e (e' ▸ hqm)
  -- in `P'` such an edge is impossible
  have h1 : ¬ I.Hard P' x (P q) := by
    intro hh
    have hE := hh.1
    rcases h.mv x e with ⟨hU, h' | h' | h'⟩ | ⟨hz, h' | h'⟩ <;> rw [h'] at hE
    · obtain ⟨hb, k, hk⟩ := I.edge_mild_a x _ hm.1 hE (by omega)
      rcases hU with hs | hl
      · exact hxq (uh (by rw [hs.2.2]; exact mem_singleton_self _) hb)
      · have := mem_inter.1 hk; exact hxq (uh (by rw [hl.2]; exact this.2) this.1)
    · rcases (I.edge_b x hm.1.1 _).1 hE with h'' | h''
      · rw [h''] at hc; simp at hc
      · rcases hU with hs | hl
        · exact e (h'.trans hs.2.2.symm)
        · obtain ⟨k, hk⟩ := card_pos.1 (by omega : 0 < (P q).card)
          exact hxq (uh (by rw [hl.2, ← h''.1]; exact hk) hk)
    · rw [(I.edge_lazy x hm.1 _).1 hE] at hc; simp at hc
    · rcases (I.edge_b x hm.1.1 _).1 hE with h'' | h''
      · rw [h''] at hc; simp at hc
      · refine hh.2 ⟨⟨hm.1, ?_, h'⟩, h''.1⟩
        rintro ⟨g, hg, hn⟩
        have hgb : g = I.b x := singleton_injective (hg.symm.trans h')
        refine I.loose_not_needed P hP.valid g ?_ (h.need I hP g hn)
        rcases h.src x hz e g (by rw [hg]; exact mem_singleton_self g) with h3 | ⟨j, h3, h4, _⟩
        · exact Or.inl h3
        · exact Or.inr ⟨j, h3, h4⟩
    · rw [(I.edge_lazy x hm.1 _).1 hE] at hc; simp at hc
  refine ⟨fun hh => ?_, fun hh => absurd hh h1⟩
  exfalso
  rcases h.mv x e with ⟨hU, _⟩ | ⟨hz, h'⟩
  · rw [((I.inU_facts P x hU).2.2.2.2 _).1 hh] at hc; simp at hc
  · have hE := hh.1
    rw [hz.1.2] at hE
    obtain ⟨hb, k, hk⟩ := I.edge_mild_a x _ hm.1 hE (by omega)
    have hk := mem_inter.1 hk
    have key : ∀ g ∈ P' x, g ∉ P q := fun g hg hg' => by
      rcases h.src x hz e g hg with h3 | ⟨j, _, h4, h5⟩
      · exact (mem_J P g).1 h3 q hg'
      · exact h5 (uh h4 hg' ▸ hqm)
    rcases h' with h' | h'
    · exact key _ (by rw [h']; exact mem_singleton_self _) hb
    · exact key k (by rw [h']; exact hk.2) hk.1

theorem Quiet.H (q : A) : I.InH P q ↔ I.InH P' q := by
  constructor
  · intro hq
    induction hq with
    | base q x h1 h2 h3 =>
      refine .base q x ((h.Q I hP q).1 h1) (fun h' => h2 ((h.Q I hP x).2 h')) ?_
      rw [h.unmoved_Q I hP q h1]; exact (h.hard I hP q x h1).1 h3
    | step q q' h1 h2 h3 ih =>
      refine .step q q' ((h.Q I hP q).1 h1) ih ?_
      unfold E; rw [h.unmoved_Q I hP q h1, h.unmoved_Q I hP q' (I.inH_InQ P q' h2)]; exact h3
  · intro hq
    induction hq with
    | base q x h1 h2 h3 =>
      have hq := (h.Q I hP q).2 h1
      refine .base q x hq (fun h' => h2 ((h.Q I hP x).1 h')) ?_
      rw [h.unmoved_Q I hP q hq] at h3; exact (h.hard I hP q x hq).2 h3
    | step q q' h1 h2 h3 ih =>
      have hq := (h.Q I hP q).2 h1
      have hq' := (h.Q I hP q').2 (I.inH_InQ P' q' h2)
      refine .step q q' hq ih ?_
      unfold E at h3; rw [h.unmoved_Q I hP q hq, h.unmoved_Q I hP q' hq'] at h3; exact h3

theorem Quiet.Q0 (q : A) : I.InQ0 P q ↔ I.InQ0 P' q := and_congr (h.Q I hP q) (not_congr (h.H I hP q))

theorem Quiet.child (o c : A) (ho : I.InU P o ∨ I.InQ P o) (ho' : I.InU P' o ∨ I.InQ P' o) (he : P' o = P o) : I.Child P o c ↔ I.Child P' o c := by
  unfold Child
  rw [he, ← h.Q0 I hP c]
  have h1 : I.InS P o ∨ I.InQ P o ∨ I.InU P o := Or.inr ho.symm
  have h2 : I.InS P' o ∨ I.InQ P' o ∨ I.InU P' o := Or.inr ho'.symm
  simp only [h1, h2, true_and]
  constructor <;> rintro ⟨h3, h4⟩ <;> refine ⟨h3, ?_⟩ <;> unfold tq E at * <;> rw [h.unmoved_Q I hP c h3.1] at * <;> exact h4

theorem Quiet.U (u : A) (hu : I.InU P u) (he : P' u = P u) : I.InU P' u := by
  rcases hu with hs | hl
  · exact Or.inl ⟨hs.1, fun ⟨g, hg, hn⟩ => hs.2.1 ⟨g, he ▸ hg, h.need I hP g hn⟩, he ▸ hs.2.2⟩
  · exact Or.inr ⟨hl.1, he ▸ hl.2⟩

/-- the chain of a member of U that does not move stays -/
theorem Quiet.cend_eq (u : A) (hu : I.InU P u) (he : P' u = P u) : I.cend P' u = I.cend P u := by
  classical
  have hu' := h.U I hP u hu he
  have hn : ∀ z, (z = u ∨ I.InQ0 P z) → I.nextC P z = I.nextC P' z ∧ ∀ c, I.nextC P z = some c → I.InQ0 P c := by
    intro z hz
    have hez : P' z = P z := by
      rcases hz with rfl | hz
      · exact he
      · exact h.unmoved_Q I hP z hz.1
    have hz1 : I.InU P z ∨ I.InQ P z := by
      rcases hz with rfl | hz
      exacts [Or.inl hu, Or.inr hz.1]
    have hz2 : I.InU P' z ∨ I.InQ P' z := by
      rcases hz with rfl | hz
      exacts [Or.inl hu', Or.inr ((h.Q I hP z).1 hz.1)]
    have hpred : (fun c => I.Child P z c ∧ I.E P c = P z) = fun c => I.Child P' z c ∧ I.E P' c = P' z := by
      funext c
      refine propext ⟨fun ⟨h1, h2⟩ => ⟨(h.child I hP z c hz1 hz2 hez).1 h1, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
      · unfold E at *; rw [h.unmoved_Q I hP c h1.2.1.1, hez]; exact h2
      · have h1' := (h.child I hP z c hz1 hz2 hez).2 h1
        refine ⟨h1', ?_⟩
        unfold E at *; rw [h.unmoved_Q I hP c h1'.2.1.1, hez] at h2; exact h2
    refine ⟨?_, fun c hc => (I.nextC_some P z c hc).1.2.1⟩
    unfold nextC; simp only [hpred]
  have hch : I.ChainEnd P u = I.ChainEnd P' u := by
    funext z
    have h1 : ∀ z, Relation.ReflTransGen (fun x y => I.nextC P x = some y) u z → (z = u ∨ I.InQ0 P z) ∧
        Relation.ReflTransGen (fun x y => I.nextC P' x = some y) u z := by
      intro z hz
      induction hz with
      | refl => exact ⟨Or.inl rfl, Relation.ReflTransGen.refl⟩
      | tail _ h2 ih => exact ⟨Or.inr ((hn _ ih.1).2 _ h2), ih.2.tail ((hn _ ih.1).1 ▸ h2)⟩
    have h2 : ∀ z, Relation.ReflTransGen (fun x y => I.nextC P' x = some y) u z → (z = u ∨ I.InQ0 P z) ∧
        Relation.ReflTransGen (fun x y => I.nextC P x = some y) u z := by
      intro z hz
      induction hz with
      | refl => exact ⟨Or.inl rfl, Relation.ReflTransGen.refl⟩
      | tail _ h2 ih =>
        have h3 := (hn _ ih.1).1.trans h2
        exact ⟨Or.inr ((hn _ ih.1).2 _ h3), ih.2.tail h3⟩
    refine propext ⟨fun ⟨h3, h4⟩ => ?_, fun ⟨h3, h4⟩ => ?_⟩
    · have := h1 z h3; exact ⟨this.2, (hn z this.1).1 ▸ h4⟩
    · have := h2 z h3; exact ⟨this.2, (hn z this.1).1.trans h4⟩
  unfold cend; simp only [hch]

theorem Quiet.low (t : G) (ht : I.LowT P' t) : I.LowT P t := by
  obtain ⟨i, hi, ha⟩ := ht
  by_cases e : P' i = P i
  · exact ⟨i, ⟨hi.1, e ▸ hi.2⟩, ha⟩
  · rcases h.mv i e with ⟨hU, _⟩ | ⟨⟨_, u, hu, ha'⟩, _⟩
    · exact ⟨i, (I.inU_facts P i hU).2.2.1, ha⟩
    · exact ⟨u, (I.inU_facts P u hu).2.2.1, ha'.trans ha⟩

include hP' in
/-- an edge with three goods that is a claim on an agent that does not move, with its goods still there, stays one -/
theorem Quiet.claim (u x : A) (hu : I.InU P u) (he : P' u = P u) (h3 : (I.T3 x).card = 3) (hax : P x = {I.a x}) (hc : I.Claim P (I.cend P u) x (I.T3 x)) (hx : I.Frozen P x)
    (hJ : ∀ g ∈ I.T3 x, g ∉ P (I.cend P u) → g ∈ J P')
    (hk : ∀ f, I.ZU P f → P' f = {I.b f} → ¬ I.K f ⊆ I.T3 x) :
    I.Claim P' (I.cend P' u) x (I.T3 x) ∧ P' (I.cend P' u) = P (I.cend P u) := by
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  have hze := h.cend_eq I hP u hu he
  set z := I.cend P u with hz
  have hzf := (I.cend_card P hP u hu).1
  have hezP : P' z = P z := by
    rcases I.cend_eq_or P hP u with e | e
    · rw [hz, e]; exact he
    · exact h.unmoved_Q I hP z e.1
  have hbT : I.b x ∈ I.T3 x := by simp [T3]
  have hcT : I.c x ∈ I.T3 x := by simp [T3]
  have hnotin : ∀ g ∈ I.T3 x, g ∉ P' x := fun g hg hgx => by
    by_cases hgz : g ∈ P z
    · exact hc.1 (I.unique_holder P' hP'.valid.toIsState hgx (hezP ▸ hgz))
    · exact (mem_J P' g).1 (hJ g hg hgz) x hgx
  have hxm : P' x = P x := by
    by_contra e
    rcases h.mv x e with ⟨hU, _⟩ | ⟨hZ, e' | e'⟩
    · exact (I.inU_facts P x hU).2.1 hx
    · exact hnotin _ hbT (by rw [e']; exact mem_singleton_self _)
    · exact hnotin _ hcT (by rw [e']; simp [K])
  refine ⟨?_, by rw [hze]; exact hezP⟩
  rw [hze]
  refine ⟨hc.1, ⟨hxm ▸ hc.2.1.1, fun h' => ?_⟩, fun g hg => ?_, fun y T' hy hE hss => ?_⟩
  · have := I.K_card x h'.1.1.1; rw [← h'.2] at this; omega
  · by_cases hgz : g ∈ P z
    · rw [hezP]; exact mem_union_left _ hgz
    · exact mem_union_right _ (hJ g hg hgz)
  · have nn : ∀ g ∈ I.T3 x, ¬ I.Needed P' g := fun g hg hn => I.not_needed P hP.valid z hzf g (hc.2.2.1 hg) (h.need I hP g hn)
    have meet : ∀ g ∈ T', g ∉ P y := fun g hg hgy => by
      rcases mem_union.1 (hc.2.2.1 (hss.1 hg)) with h' | h'
      · exact hy (uh hgy h')
      · exact (mem_J P g).1 h' y hgy
    by_cases e : P' y = P y
    · exact hc.2.2.2 y T' hy (e ▸ hE) hss
    have hm := h.mild I hP y e
    have one : ∀ g, T' ≠ {g} := fun g e' => nn g (hss.1 (by rw [e']; exact mem_singleton_self g)) ⟨y, e' ▸ hE⟩
    rcases h.mv y e with ⟨hU, h' | h' | h'⟩ | ⟨hz', h' | h'⟩ <;> rw [h'] at hE
    · have h2 : 2 ≤ T'.card := by
        by_contra hc'
        have h0 := card_pos.2 (I.edge_nonempty y _ T' hE)
        obtain ⟨g, hg⟩ := card_eq_one.1 (by omega : T'.card = 1)
        exact one g hg
      obtain ⟨hb, k, hk'⟩ := I.edge_mild_a y _ hm.1 hE h2
      have hk' := mem_inter.1 hk'
      rcases hU with hs | hl
      · exact meet _ hb (by rw [hs.2.2]; exact mem_singleton_self _)
      · exact meet k hk'.1 (by rw [hl.2]; exact hk'.2)
    · rcases (I.edge_b y hm.1.1 _).1 hE with h'' | h''
      · exact one _ h''
      · rcases hU with hs | hl
        · exact e (h'.trans hs.2.2.symm)
        · obtain ⟨k, hk'⟩ := I.edge_nonempty y _ T' hE
          exact meet k hk' (by rw [hl.2, ← h''.1]; exact hk')
    · exact one _ ((I.edge_lazy y hm.1 _).1 hE)
    · rcases (I.edge_b y hm.1.1 _).1 hE with h'' | h''
      · exact one _ h''
      · exact hk y hz' h' (h''.1 ▸ hss.1)
    · exact one _ ((I.edge_lazy y hm.1 _).1 hE)

include hC hP' in
/-- **7.8**, second half: the commits stay -/
theorem Quiet.csys : I.CSys P' C ∧ ∀ u x, C u = some x → I.cst P' u x = I.cst P u x := by
  have key : ∀ u x, C u = some x → I.IsCommit P' u x ∧ I.cst P' u x = I.cst P u x := by
    intro u x hu
    have hcm := hC.com u x hu
    obtain ⟨hU, hc, hss⟩ := id hcm
    have he := h.com u (by rw [hu]; rfl)
    have hf := Frame.commit_facts hP u x hcm
    have hcg : ∀ g ∈ I.cst P u x, g ∈ I.comGoods P C := fun g hg => by
      simp only [comGoods, mem_filter, mem_univ, true_and]; exact ⟨u, x, hu, hg⟩
    have := h.claim I hP hP' u x (Or.inr hU) he (Frame.commit_card hP u x hcm) (Frame.commit_top hP u x hcm) hc hf.1 (fun g hg hgz => h.cg (hcg g (mem_sdiff.2 ⟨hg, hgz⟩))) (fun f hz hb hK => by
      obtain ⟨g, hgK, hg⟩ := h.kb f hz hb
      have hgT := hK hgK
      rw [hf.2.2.2.1, mem_union] at hgT
      have hzone : g ∈ P (I.cend P u) → g ∈ I.zone P u := fun h' => (I.mem_zone P u g).2 ⟨_, I.desc_cend P hP u, h'⟩
      rcases hg with hg | ⟨u', hu', hcu', hg⟩ | ⟨r, hr, hg⟩
      · have := mem_sdiff.1 hg
        rcases hgT with h' | h'
        · exact (mem_J P g).1 this.1 _ h'
        · exact this.2 (hcg g h')
      · rcases hgT with h' | h'
        · refine disjoint_left.1 (I.zone_disj P hP u u' (Or.inr (Or.inr hU)) (Or.inr hu') fun e => ?_) (hzone h') hg
          rw [← e, hu] at hcu'; cases hcu'
        · exact disjoint_left.1 (I.zone_disj_J P u') hg (hf.2.2.1 h')
      · rcases hgT with h' | h'
        · refine disjoint_left.1 (I.zone_disj P hP u r (Or.inr (Or.inr hU)) (Or.inl hr) fun e => ?_) (hzone h') hg
          exact I.dom_not_U P r (Or.inr (Or.inl hr)) (e ▸ Or.inr hU)
        · exact disjoint_left.1 (I.zone_disj_J P r) hg (hf.2.2.1 h'))
    exact ⟨⟨⟨hU.1, he.trans hU.2⟩, this.1, by rw [this.2]; exact hss⟩, by unfold cst; rw [this.2]⟩
  refine ⟨⟨fun u x hu => (key u x hu).1, fun u u' x x' hne hu hu' => ?_⟩, fun u x hu => (key u x hu).2⟩
  rw [(key u x hu).2, (key u' x' hu').2]; exact hC.disj u u' x x' hne hu hu'
end

end Core
end EFX.K4
