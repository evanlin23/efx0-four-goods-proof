import Lean4k.S8.Inv
import Lean4k.S8.Step
import Lean4k.S8.Place
import Lean4k.S5.L5_3
import Lean4k.Helpers.w02.MainLeg
/-! # The leg of the main, and the new holders (ALGO_TARGET4, Section 7, cases 5 and 6) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the edge of an arc lies in the zone of its owner together with its cost, and the cost lies in `J` -/
theorem arc_in (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsOption P y α ∨ I.IsLanding P y α) :
    α.T ⊆ I.zone P y ∪ α.D ∧ α.D ⊆ J P := by
  rcases h with h | h
  · obtain ⟨f, hf, _⟩ := I.deliver_option P hP y hy α h; exact ⟨hf.wsub, hf.dJ⟩
  · obtain ⟨f, hf⟩ := I.deliver_landing P hP y hy α h; exact ⟨hf.wsub, hf.dJ⟩

/-- the edges of two loaded agents that are carried out in full have no common good -/
theorem Ld.edge_disj {P : State A G} {C : A → Option A} {F : I.Frame P C} {L : Ld A G} (hP : I.Max2 P) (h : L.Ok I F) (m m' : A) (hne : m ≠ m') (β β' : Arc A G)
    (h1 : L.σ m = some β) (h1' : L.σ m' = some β') (h2 : m ∉ L.Ch) (h2' : m' ∉ L.Ch) : Disjoint β.T β'.T := by
  have hh := h.host m β h1
  have hh' := h.host m' β' h1'
  have a := I.arc_in P hP m hh β (h.arc m β h1)
  have a' := I.arc_in P hP m' hh' β' (h.arc m' β' h1')
  have c : L.cost m = β.D := by unfold Ld.cost; rw [h1]; exact ite_eq_right h2
  have c' : L.cost m' = β'.D := by unfold Ld.cost; rw [h1']; exact ite_eq_right h2'
  have hd := h.dj m m' hne
  rw [c, c'] at hd
  refine disjoint_of_subset_left a.1 (disjoint_of_subset_right a'.1 ?_)
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨I.zone_disj P hP m m' hh hh' hne, disjoint_of_subset_right a'.2 (I.zone_disj_J P m)⟩,
    (disjoint_of_subset_right a.2 (I.zone_disj_J P m')).symm, hd⟩

section
variable (P : State A G) (C : A → Option A) (h : I.Ctx P C) (F : I.Frame P C) (L : Ld A G) (hb : A → Finset G) (v : A) (hi : I.PInv F L hb v)
include h hi

/-- the walk from `v` with the new arc: the last loaded agent `m` before the first `z = z_t` on it, and its end `v'`. The exit of `m` is `z`, or it is in
`H` and the walk from it stays in `H` until `z`. -/
theorem main_leg (α : Arc A G) (hα : I.IsOption P v α ∨ I.IsLanding P v α) (hD : α.D ⊆ pile P hb)
    (hok : (L.add v α).Ok I F) (hac : (L.add v α).Acyc I F) :
    ∃ m β v', (L.add v α).Reach I F v m ∧ (L.add v α).σ m = some β ∧ I.IsOption P m β ∧ (I.ZU P β.x ∨ I.HZ P F.nx β.x) ∧
      (I.InS P m ∨ (L.add v α).Chain I P v m) ∧ (L.add v α).Reach I F m v' ∧ I.Lazy P v' ∧ v' ≠ v ∧ L.σ v' = none := by
  obtain ⟨m, β, v', h1, h2, h3, h4, h5⟩ := I.main_leg_proof P C h F L hb v hi α hok hac
  exact ⟨m, β, v', h1, h2, h3, Frame.HZ.split I h4, h5⟩

/-- cases 5 and 6: the last giver `m` is carried out cheaply from now on, and the holders change. If the cost of the new arc is empty, or `m = v`, then
the holders stay the same. Otherwise `m` holds one good of the cost, and the other one is held in the zone of `v` (by `place_one`). -/
theorem main_hold (α : Arc A G) (hα : I.IsOption P v α ∨ I.IsLanding P v α) (hD : α.D ⊆ pile P hb)
    (hmin : ∀ β, (I.IsOption P v β ∨ I.IsLanding P v β) → β.D ⊆ pile P hb → ¬ β.D ⊂ α.D) (m : A) (β : Arc A G)
    (hm : I.InS P m ∨ (L.add v α).Chain I P v m) (hβ : (L.add v α).σ m = some β) (ho : I.IsOption P m β) (hr : I.Rel F β)
    (hmc : m ∉ L.Ch) :
    ∃ hb', I.Hold P ((L.add v α).chp m) hb' ∧ ∀ g ∈ I.comGoods P C, ∃ i, g ∈ hb' i := by
  classical
  have hP := h.toOptimal.max2
  have hvU : I.InU P v := Or.inr hi.lz
  have hvf := (I.inU_facts P v hvU).2.1
  have hvS : ¬ (I.InS P v ∨ I.Soft P v) := by
    rintro (h' | h')
    · exact I.dom_not_U P v (Or.inr (Or.inl h')) hvU
    · exact I.K_ne_single v h'.1.1 _ (hi.lz.2.symm.trans h'.2.2)
  have sv : (L.add v α).σ v = some α := Function.update_self ..
  have so : ∀ x, x ≠ v → (L.add v α).σ x = L.σ x := fun x hx => Function.update_of_ne hx _ _
  have cv : v ∉ L.Ch := fun hc => by obtain ⟨γ, h1, _⟩ := hi.ok.ch v hc; rw [hi.un] at h1; cases h1
  have cm : ((L.add v α).chp m).cost m = ∅ := by
    have e : ((L.add v α).chp m).σ m = some β := hβ
    unfold Ld.cost; rw [e]; exact ite_eq_left (mem_insert_self _ _)
  have co : ∀ x, x ≠ v → ((L.add v α).chp m).cost x ⊆ L.cost x := fun x hx => by
    have e : ((L.add v α).chp m).σ x = L.σ x := so x hx
    unfold Ld.cost; rw [e]
    cases L.σ x with
    | none => exact Subset.refl _
    | some γ =>
      show (if x ∈ insert m L.Ch then ∅ else γ.D) ⊆ if x ∈ L.Ch then ∅ else γ.D
      by_cases h1 : x ∈ L.Ch
      · simp [h1]
      · by_cases h2 : x ∈ insert m L.Ch <;> simp [h1, h2]
  have cvD : ((L.add v α).chp m).cost v ⊆ α.D := by
    have e : ((L.add v α).chp m).σ v = some α := sv
    unfold Ld.cost; rw [e]
    show (if v ∈ insert m L.Ch then ∅ else α.D) ⊆ α.D
    by_cases h2 : v ∈ insert m L.Ch <;> simp [h2]
  have ow : ∀ x γ, ((L.add v α).chp m).σ x = some γ → x ∉ ((L.add v α).chp m).Ch → I.InS P x ∨ I.Soft P x → x ≠ v ∧ x ≠ m ∧ hb x = γ.D :=
    fun x γ hx hc hS => by
      have hxv : x ≠ v := fun e => hvS (e ▸ hS)
      have hc : x ∉ insert m L.Ch := hc
      rw [mem_insert, not_or] at hc
      exact ⟨hxv, hc.1, hi.hold.own x γ ((so x hxv).symm.trans hx) hc.2 hS⟩
  have ul : ∀ u, ((L.add v α).chp m).σ u = none → u ≠ v ∧ L.σ u = none := fun u hu => by
    have hu : (L.add v α).σ u = none := hu
    have hne : u ≠ v := by rintro rfl; rw [sv] at hu; cases hu
    exact ⟨hne, (so u hne).symm.trans hu⟩
  by_cases hsame : m = v ∨ α.D = ∅
  · -- the holders stay the same
    refine ⟨hb, ⟨hi.hold.sub, hi.hold.dj, hi.hold.fr, hi.hold.ok, fun x g hg => ?_, fun x γ hx hc hS => (ow x γ hx hc hS).2.2,
      fun u hu hs => hi.hold.un u hu (ul u hs).2⟩, hi.gj⟩
    by_cases hx : x = v
    · subst hx
      rcases hsame with e | e
      · subst e; rw [cm] at hg; simp at hg
      · have := cvD hg; rw [e] at this; simp at this
    · exact hi.hold.cov x g (co x hx hg)
  push Not at hsame
  obtain ⟨hmv, hD0⟩ := hsame
  have hmS : I.InS P m ∨ I.Soft P m := hm.imp id fun hc => by
    rcases Relation.ReflTransGen.cases_tail hc with e | ⟨y, _, γ, _, hγ, e⟩
    · exact absurd e hmv
    · exact e ▸ hγ.1
  have hmh : I.InS P m ∨ I.InU P m := hmS.imp id Or.inl
  have hm0 : ¬ I.InQ0 P m := I.host_not_Q0 P m hmh
  have hmf : I.Free P m := hmS.elim (fun h => h.1) fun h => h.2.1
  have hm1 : (P m).card = 1 := hmS.elim (fun h => h.2.2.1) fun h => by rw [h.2.2]; exact card_singleton _
  have hβL : L.σ m = some β := (so m hmv).symm.trans hβ
  have hbm : hb m = β.D := hi.hold.own m β hβL hmc hmS
  have hCm : C m = none := by
    cases e : C m with
    | none => rfl
    | some x =>
      have hl := (h.csys.com m x e).1
      rcases hmS with hS | hS
      · exact absurd (Or.inr hl) (I.dom_not_U P m (Or.inr (Or.inl hS)))
      · exact absurd (hl.2.symm.trans hS.2.2) (I.K_ne_single m hS.1.1 _)
  have hpJ : pile P hb ⊆ J P := sdiff_subset
  have hph : ∀ g ∈ α.D, ∀ i, g ∉ hb i := fun g hg i hc => (mem_sdiff.1 (hD hg)).2 (mem_biUnion.2 ⟨i, mem_univ i, hc⟩)
  have hvz : ∀ i, I.Desc P v i → hb i = ∅ := hi.hold.un v hvU hi.un
  -- `m` holds `g₂`, and the rest of the cost is held in the zone of `v`
  obtain ⟨y, E, g₂, hDE, hgE, hy, hyo⟩ : ∃ (y : A) (E : Finset G) (g₂ : G), α.D = insert g₂ E ∧ g₂ ∉ E ∧ I.Desc P v y ∧
      ∀ j T, y ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P y ∪ E := by
    have hc := (I.main_cost P C h F L hb v hi α hα hD).1
    have hc0 := card_pos.2 hD0
    rcases (by omega : α.D.card = 1 ∨ α.D.card = 2) with h1 | h2
    · obtain ⟨g, hg⟩ := card_eq_one.1 h1
      refine ⟨v, ∅, g, by rw [hg]; rfl, notMem_empty g, Relation.ReflTransGen.refl, fun j T hj hT => ?_⟩
      have := hi.hold.ok v j T hj hT
      rwa [hvz v Relation.ReflTransGen.refl] at this
    · obtain ⟨g₂, g₁, hne, hg⟩ := card_eq_two.1 h2
      have hg1 : g₁ ∈ α.D := by rw [hg]; simp
      have hlt : ({g₁} : Finset G) ⊂ α.D := by
        rw [hg]; exact ⟨by simp, fun hs => hne (mem_singleton.1 (hs (mem_insert_self _ _)))⟩
      obtain ⟨y, hy, hyo⟩ := I.place_one P hP v hvU g₁ (hpJ (hD hg1)) fun γ hγ =>
        have key : (I.IsOption P v γ ∨ I.IsLanding P v γ) → False := fun h' =>
          hmin γ h' ((hγ.trans hlt.1).trans hD) (Finset.ssubset_of_subset_of_ssubset hγ hlt)
        ⟨fun h' => key (Or.inl h'), fun h' => key (Or.inr h')⟩
      exact ⟨y, {g₁}, g₂, hg, by simpa using hne, hy, fun j T hj hT => hyo j T hj.symm hT⟩
  have hED : E ⊆ α.D := by rw [hDE]; exact subset_insert _ _
  have hg2 : g₂ ∈ α.D := by rw [hDE]; exact mem_insert_self _ _
  have hy0 : hb y = ∅ := hvz y hy
  have hyv : y = v ∨ I.InQ0 P y := Frame.desc_cases hy
  have hym : y ≠ m := by
    rintro rfl; exact hyv.elim hmv hm0
  have hyf : I.Free P y := hyv.elim (fun e => e ▸ hvf) fun hq => (I.lemma4_4a P hP y hq.1).1
  let hb' : A → Finset G := Function.update (Function.update hb m {g₂}) y E
  have ey : hb' y = E := Function.update_self ..
  have em : hb' m = {g₂} := by
    show Function.update (Function.update hb m {g₂}) y E m = _
    rw [Function.update_of_ne hym.symm]; exact Function.update_self ..
  have eo : ∀ i, i ≠ y → i ≠ m → hb' i = hb i := fun i h1 h2 => by
    show Function.update (Function.update hb m {g₂}) y E i = _
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
  have cs : ∀ i, i = y ∨ i = m ∨ (i ≠ y ∧ i ≠ m) := fun i => by tauto
  -- goods that were held by an agent other than `m` are still held
  have keep : ∀ g i, g ∈ hb i → g ∉ β.D → ∃ i, g ∈ hb' i := fun g i hg hn => by
    refine ⟨i, ?_⟩
    rw [eo i (fun e => by rw [e, hy0] at hg; simp at hg) (fun e => by rw [e, hbm] at hg; exact hn hg)]; exact hg
  have hnew : ∀ i, i ≠ y → i ≠ m → Disjoint α.D (hb' i) := fun i h1 h2 => by
    rw [eo i h1 h2]; exact disjoint_left.2 fun g hg => hph g hg i
  have hEg : Disjoint E {g₂} := disjoint_singleton_right.2 hgE
  refine ⟨hb', ⟨fun i => ?_, fun i j hij => ?_, fun i hne => ?_, fun i j T hij hT => ?_, fun x g hg => ?_, fun x γ hx hc hS => ?_, fun u hu hs i hd => ?_⟩, fun g hg => ?_⟩
  · rcases cs i with rfl | rfl | ⟨h1, h2⟩
    · rw [ey]; exact (hED.trans hD).trans hpJ
    · rw [em]; exact singleton_subset_iff.2 (hpJ (hD hg2))
    · rw [eo i h1 h2]; exact hi.hold.sub i
  · rcases cs i with rfl | rfl | ⟨h1, h2⟩ <;> rcases cs j with rfl | rfl | ⟨h3, h4⟩
    · exact absurd rfl hij
    · rw [ey, em]; exact hEg
    · rw [ey]; exact disjoint_of_subset_left hED (hnew j h3 h4)
    · rw [ey, em]; exact hEg.symm
    · exact absurd rfl hij
    · rw [em]; exact disjoint_of_subset_left (singleton_subset_iff.2 hg2) (hnew j h3 h4)
    · rw [ey]; exact (disjoint_of_subset_left hED (hnew i h1 h2)).symm
    · rw [em]; exact (disjoint_of_subset_left (singleton_subset_iff.2 hg2) (hnew i h1 h2)).symm
    · rw [eo i h1 h2, eo j h3 h4]; exact hi.hold.dj i j hij
  · rcases cs i with rfl | rfl | ⟨h1, h2⟩
    · exact hyf
    · exact hmf
    · rw [eo i h1 h2] at hne; exact hi.hold.fr i hne
  · rcases cs i with rfl | rfl | ⟨h1, h2⟩
    · rw [ey]; exact hyo j T hij hT
    · rw [em]; intro hs
      have h1 := card_lt_card hs
      have h2 := card_union_le (P i) {g₂}
      rw [hm1, card_singleton] at h2
      have h0 := card_pos.2 (I.edge_nonempty _ _ _ hT)
      obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
      refine I.not_needed P hP.valid i hmf g ?_ ⟨j, hT⟩
      exact mem_union.2 ((mem_union.1 (hs.1 (mem_singleton_self g))).imp id fun h => by rw [mem_singleton.1 h]; exact hpJ (hD hg2))
    · rw [eo i h1 h2]; exact hi.hold.ok i j T hij hT
  · by_cases hxm : x = m
    · rw [hxm, cm] at hg; simp at hg
    by_cases hxv : x = v
    · have := cvD (hxv ▸ hg)
      rw [hDE, mem_insert] at this
      rcases this with rfl | h'
      · exact ⟨m, by rw [em]; exact mem_singleton_self _⟩
      · exact ⟨y, by rw [ey]; exact h'⟩
    · have hg := co x hxv hg
      obtain ⟨i, hgi⟩ := hi.hold.cov x g hg
      have hcm : L.cost m = β.D := by unfold Ld.cost; rw [hβL]; exact ite_eq_right hmc
      exact keep g i hgi fun h' => disjoint_left.1 (hi.ok.dj x m hxm) hg (hcm ▸ h')
  · obtain ⟨h1, h2, h3⟩ := ow x γ hx hc hS
    rw [eo x (fun e => ?_) h2]; exact h3
    rcases hyv with h' | h'
    · exact h1 (e.trans h')
    · exact I.host_not_Q0 P x (hS.imp id Or.inl) (e ▸ h')
  · obtain ⟨h1, h2⟩ := ul u hs
    rw [eo i (fun e => ?_) (fun e => ?_)]
    · exact hi.hold.un u hu h2 i hd
    · exact h1 (I.root_unique P hP.toTT u v i hd (e ▸ hy) (I.host_not_Q0 P u (Or.inr hu)) (I.host_not_Q0 P v (Or.inr hvU)))
    · rcases Frame.desc_cases hd with h' | h'
      · rw [← h', e, hβL] at h2; cases h2
      · exact hm0 (e ▸ h')
  · obtain ⟨i, hgi⟩ := hi.gj g hg
    exact keep g i hgi fun h' => (mem_sdiff.1 (hi.ok.gj m β hβL hCm h')).2 hg

/-- if the cost of the new arc is empty, then nobody has to be made cheap -/
theorem add_hold (α : Arc A G) (h0 : α.D = ∅) : I.Hold P (L.add v α) hb := by
  classical
  have so : ∀ m, m ≠ v → (L.add v α).σ m = L.σ m := fun m hm => Function.update_of_ne hm _ _
  have sv : (L.add v α).σ v = some α := Function.update_self ..
  refine ⟨hi.hold.sub, hi.hold.dj, hi.hold.fr, hi.hold.ok, fun m g hg => ?_, fun m β hm hc ho => ?_, fun u hu hn => ?_⟩
  · by_cases e : m = v
    · subst e; unfold Ld.cost at hg; rw [sv] at hg; simp [h0] at hg
    · refine hi.hold.cov m g ?_
      unfold Ld.cost at hg ⊢; rwa [so m e] at hg
  · by_cases e : m = v
    · subst e
      rcases ho with ho | ho
      · exact absurd (Or.inr hi.lz) (I.dom_not_U P m (Or.inr (Or.inl ho)))
      · exact absurd (hi.lz.2.symm.trans ho.2.2) (I.K_ne_single m hi.lz.1.1 _)
    · rw [so m e] at hm; exact hi.hold.own m β hm hc ho
  · have e : u ≠ v := by rintro rfl; rw [sv] at hn; cases hn
    rw [so u e] at hn; exact hi.hold.un u hu hn

omit h hi in
/-- only a lazy agent has an option without cost -/
theorem cost_ne (hP : I.Max2 P) (m : A) (hm : I.InS P m ∨ I.Soft P m) (β : Arc A G) (ho : I.IsOption P m β) : β.D ≠ ∅ := by
  intro h0
  have h2 := I.option_two P hP m (hm.imp id Or.inl) β ho
  have hc : I.cend P m = m ∧ (P m).card = 1 := by
    have : (P m).card = 1 := hm.elim (fun h => h.2.2.1) fun h => by rw [h.2.2]; simp
    exact ⟨I.cend_one P hP m this, this⟩
  rcases ho.2.2 with ⟨_, hcl⟩ | ⟨q, _, _, _, _, k, _, g, hg, hT⟩
  · have hs : β.T ⊆ P m := fun g hg => by
      rcases mem_union.1 (hcl.2.2.1 hg) with h' | h'
      · rwa [hc.1] at h'
      · have : g ∈ β.D := by rw [ho.2.1]; exact mem_inter.2 ⟨hg, h'⟩
        rw [h0] at this; simp at this
    have := card_le_card hs; omega
  · have : g ∈ β.D := by rw [ho.2.1, hT]; exact mem_inter.2 ⟨by simp, hg⟩
    rw [h0] at this; simp at this

omit h hi in
/-- making `m` cheap keeps the static conditions -/
theorem chp_ok (hP : I.Max2 P) (L' : Ld A G) (h' : L'.Ok I F) (m : A) (β : Arc A G) (hβ : L'.σ m = some β) (ho : I.IsOption P m β) (hr : I.Rel F β)
    (hc : C m = none) (hm : m ∉ L'.Ch) : (L'.chp m).Ok I F := by
  have cs : ∀ x, (L'.chp m).cost x ⊆ L'.cost x := fun x => by
    unfold Ld.cost Ld.chp
    dsimp only
    cases L'.σ x with
    | none => exact Subset.refl _
    | some γ =>
      by_cases h1 : x ∈ L'.Ch
      · simp [h1]
      · by_cases h2 : x ∈ insert m L'.Ch <;> simp [h1, h2]
  -- the edge of `m` contains `b_z` and a good of `K_z`
  have hzk := I.option_zu P hP m (h'.host m β hβ) β ho
  refine ⟨h'.host, h'.S, fun u x hu => ⟨(h'.com u x hu).1, fun hm' => ?_⟩, h'.arc, h'.tl, h'.mz, h'.gj,
    fun x y hne => disjoint_of_subset_left (cs x) (disjoint_of_subset_right (cs y) (h'.dj x y hne)), fun l hl => ?_, fun l hl α hα hz x γ hγ hx => ?_⟩
  · rcases mem_insert.1 hm' with e | e
    · rw [e, hc] at hu; cases hu
    · exact (h'.com u x hu).2 e
  · rcases mem_insert.1 hl with rfl | hl
    · refine ⟨β, hβ, ho, ?_⟩
      rcases hr with ⟨hz, hbD⟩ | ⟨hz, hD⟩
      · exact Or.inl ⟨hz, fun hJ => hbD (by rw [ho.2.1]; exact mem_inter.2 ⟨(hzk hz).1, hJ⟩)⟩
      · have he := (I.exits P hP l (h'.host l β hβ) β ho).2.2.2 hD hz.1
        exact Or.inr ⟨hz, he.1, he.2.2.1⟩
    · exact h'.ch l hl
  · have hx' : x ≠ m ∧ x ∉ L'.Ch := by
      have : x ∉ insert m L'.Ch := hx
      rw [mem_insert, not_or] at this; exact this
    rcases mem_insert.1 hl with rfl | hl
    · have hα : L'.σ l = some α := hα
      rw [hβ] at hα; cases hα
      obtain ⟨k, hk, hk'⟩ := (hzk hz).2
      exact fun hs => disjoint_left.1 (Ld.edge_disj I hP h' l x hx'.1.symm β γ hβ hγ hm hx'.2) hk' (hs.1 hk)
    · exact h'.safe l hl α hα hz x γ hγ hx'.2
end

end Core
end EFX.K4
