import Lean4k.S8.Inv
import Lean4k.S8.Cycle
import Lean4k.S8.Alone
import Lean4k.S8.CaseK
import Lean4k.S6.Start
import Lean4k.S6.L6_3
/-! # One step of the path (ALGO_TARGET4, Section 7) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the edge of an arc lies in the zone of its owner together with its cost -/
theorem arc_region (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsOption P y α ∨ I.IsLanding P y α) :
    α.T ⊆ I.zone P y ∪ α.D := by
  have hz : ∀ q g, I.Desc P (I.cend P y) q → g ∈ P q → g ∈ I.zone P y := fun q g h1 h2 =>
    (I.mem_zone P y g).2 ⟨q, (I.desc_cend P hP y).trans h1, h2⟩
  intro g hg
  rw [mem_union]
  rcases h with h | h
  · obtain ⟨o, _, hd, _, hT, _⟩ := I.option_host P hP y hy α h
    rcases mem_union.1 (hT hg) with h1 | h1
    · exact Or.inl ((I.mem_zone P y g).2 ⟨o, hd, h1⟩)
    · exact Or.inr (by rw [h.2.1]; exact mem_inter.2 ⟨hg, h1⟩)
  · rw [h.2.2.1] at hg
    rcases h.2.2.2 with ⟨_, _, _, hD⟩ | ⟨q, hq, hch, h1⟩
    · by_cases hc : g ∈ P (I.cend P y)
      · exact Or.inl (hz _ g Relation.ReflTransGen.refl hc)
      · exact Or.inr (by rw [hD]; exact mem_sdiff.2 ⟨hg, hc⟩)
    · have hd := (I.path_desc P _ _ hch q (List.mem_of_getLast? hq)).1
      rcases h1 with ⟨h', hh', g', _, hK, hD⟩ | ⟨hK, _⟩
      · rw [hK, mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact Or.inl (hz q _ hd hh')
        · exact Or.inr (by rw [hD]; exact mem_singleton_self _)
      · exact Or.inl (hz q g hd (hK ▸ hg))

theorem arc_cost_J (P : State A G) (y : A) (α : Arc A G) (h : I.IsOption P y α ∨ I.IsLanding P y α) : α.D ⊆ J P := by
  rcases h with h | h
  · rw [h.2.1]; exact inter_subset_right
  · rcases h.2.2.2 with ⟨_, _, h1, hD⟩ | ⟨q, _, _, ⟨_, _, g, hg, _, hD⟩ | ⟨_, g, hg, hD, _⟩⟩
    · rw [hD]; exact h1
    · rw [hD]; exact singleton_subset_iff.2 hg
    · rw [hD]; exact singleton_subset_iff.2 hg

section
variable (P : State A G) (C : A → Option A) (h : I.Ctx P C) (F : I.Frame P C) (L : Ld A G) (hb : A → Finset G) (v : A) (hi : I.PInv F L hb v)
include h hi

/-- 4.2 and case 1: the main has an arc in the pile -/
theorem main_arc : ∃ α, (I.IsOption P v α ∨ I.IsLanding P v α) ∧ α.D ⊆ pile P hb := by
  have hP := h.toOptimal.max2
  have hpf := I.pile_facts P C F L hb hi.toInv
  have hpJ : pile P hb ⊆ J P := sdiff_subset
  rcases I.lemma6_3' P hP (h.ns P hP.toTT) v (Or.inr (Or.inr hi.lz)) (pile P hb) hb hpJ hpf.2.2 (hi.hold.un v (Or.inr hi.lz) hi.un)
    hi.hold.fr hi.hold.ok ∅ (by simp) with ⟨α, h1, h2⟩ | ⟨α, h1, h2, _⟩ | ⟨j, hj, _, _, hK⟩
  · exact ⟨α, Or.inl h1, h2⟩
  · exact ⟨α, Or.inr h1, h2⟩
  · have : Nonempty A := ⟨v⟩
    exact (I.alone_self P hP (I.lemma4_9 P hP (h.ns P hP.toTT)).2 C F L hi.ok hi.acyc j hj (hi.soft j hj) (hK.trans hpJ)
      (fun m => disjoint_of_subset_left hK (hpf.2.1 m)) hi.chs).elim

/-- case 2 (one more commit), and the size of the cost -/
theorem main_cost (α : Arc A G) (hα : I.IsOption P v α ∨ I.IsLanding P v α) (hD : α.D ⊆ pile P hb) :
    α.D.card ≤ 2 ∧ ∃ g ∈ α.T, g ∈ I.zone P v := by
  have hP := h.toOptimal.max2
  have hvU : I.InU P v := Or.inr hi.lz
  have hz : ∀ q g, I.Desc P (I.cend P v) q → g ∈ P q → g ∈ I.zone P v := fun q g h1 h2 =>
    (I.mem_zone P v g).2 ⟨q, (I.desc_cend P hP v).trans h1, h2⟩
  rcases hα with hα | hα
  · rcases hα.2.2 with ⟨_, hcl⟩ | ⟨q, hq, hch, _, _, k, hk, g, hg, hT⟩
    · have hne : ∃ g ∈ α.T, g ∈ P (I.cend P v) := by
        by_contra hn
        push Not at hn
        obtain ⟨j, hj, hK⟩ := I.lemma4_3 P hP _ _ hcl.2.1 fun g hg => (mem_union.1 (hcl.2.2.1 hg)).resolve_left (hn g hg)
        have hje : j = I.cend P v := by
          by_contra k
          exact hcl.2.2.2 j _ k (by rw [hj.2.2]; exact (I.edge_b j hj.1.1 _).2 (Or.inr ⟨rfl, Or.inl hj.1⟩)) hK
        rcases Frame.desc_cases (I.desc_cend P hP v) with e | e
        · rw [e] at hje; subst hje
          exact I.K_ne_single j hj.1.1 _ (hi.lz.2.symm.trans hj.2.2)
        · exact I.inU_not_Q P j (Or.inl hj) (hje ▸ e.1)
      obtain ⟨g, hg, hgz⟩ := hne
      refine ⟨?_, g, hg, hz _ g Relation.ReflTransGen.refl hgz⟩
      by_cases hD0 : α.D = ∅
      · rw [hD0]; simp
      have h3 : α.T.card ≤ 3 := by
        have hex := I.exits P hP v (Or.inr hvU) α hα
        rcases hex.2.2.1 hD0 with ⟨t, ht, _⟩ | hH
        · have hR : (I.R α.x).card ≤ 4 := card_le_four
          have ht' : t ∈ I.R α.x := I.adm_sub _ (hP.adm α.x) (by rw [ht]; exact mem_singleton_self t)
          have hs : α.T ⊆ (I.R α.x).erase t := fun y hy => mem_erase.2 ⟨fun e =>
            disjoint_left.1 (I.edge_disj _ hcl.2.1.1) hy (by rw [ht, e]; exact mem_singleton_self t), I.edge_sub _ hcl.2.1.1 hy⟩
          have := card_le_card hs
          rw [card_erase_of_mem ht'] at this; omega
        · have := (hex.2.2.2 hD0 hH).2.2.2; omega
      have h1 : α.D ⊆ α.T.erase g := fun x hx => by
        rw [hα.2.1] at hx
        exact mem_erase.2 ⟨fun e => (mem_J P x).1 (mem_inter.1 hx).2 _ (e ▸ hgz), (mem_inter.1 hx).1⟩
      have h2 := card_le_card h1
      rw [card_erase_of_mem hg] at h2; omega
    · have hd := (I.path_desc P _ _ hch q (List.mem_of_getLast? hq)).1
      refine ⟨?_, k, by rw [hT]; exact mem_insert_self _ _, hz q k hd hk⟩
      rw [hα.2.1, hT]
      exact (card_le_card inter_subset_left).trans card_le_two
  · have hK2 := I.K_card α.x hα.1.1.1
    rcases hα.2.2.2 with ⟨_, ⟨g, hg⟩, _, hDe⟩ | ⟨q, hq, hch, h1⟩
    · obtain ⟨h1, h2⟩ := mem_inter.1 hg
      exact ⟨by rw [hDe]; exact (card_le_card sdiff_subset).trans hK2.le, g, by rw [hα.2.2.1]; exact h1, hz _ g Relation.ReflTransGen.refl h2⟩
    · have hd := (I.path_desc P _ _ hch q (List.mem_of_getLast? hq)).1
      rcases h1 with ⟨k, hk, g, _, hK, hDe⟩ | ⟨hK, g, _, hDe, _⟩
      · exact ⟨by rw [hDe, card_singleton]; omega, k, by rw [hα.2.2.1, hK]; exact mem_insert_self _ _, hz q k hd hk⟩
      · obtain ⟨k, hk⟩ : (I.K α.x).Nonempty := card_pos.1 (by omega)
        exact ⟨by rw [hDe, card_singleton]; omega, k, by rw [hα.2.2.1]; exact hk, hz q k hd (hK ▸ hk)⟩

/-- the arc can be added, and the path does not close (7.2, 7.3) -/
theorem main_add (α : Arc A G) (hα : I.IsOption P v α ∨ I.IsLanding P v α) (hD : α.D ⊆ pile P hb) :
    (L.add v α).Ok I F ∧ (L.add v α).Acyc I F ∧ (L.add v α).Chs I P fun u => u = v := by
  classical
  have hP := h.toOptimal.max2
  have hvU : I.InU P v := Or.inr hi.lz
  have hpf := I.pile_facts P C F L hb hi.toInv
  have sv : (L.add v α).σ v = some α := Function.update_self ..
  have so : ∀ m, m ≠ v → (L.add v α).σ m = L.σ m := fun m hm => Function.update_of_ne hm _ _
  have nv : ∀ m β, L.σ m = some β → m ≠ v := fun m β hm e => by rw [e, hi.un] at hm; cases hm
  have cv : v ∉ L.Ch := fun hc => by obtain ⟨β, h1, _⟩ := hi.ok.ch v hc; exact nv v β h1 rfl
  have Cv : C v = none := by
    cases e : C v with
    | none => rfl
    | some x => exact absurd rfl (nv v _ (hi.ok.com v x e).1)
  have key : ∀ m β, (L.add v α).σ m = some β → (m = v ∧ β = α) ∨ (m ≠ v ∧ L.σ m = some β) := fun m β hm => by
    by_cases e : m = v
    · rw [e, sv] at hm; cases hm; exact Or.inl ⟨e, rfl⟩
    · rw [so m e] at hm; exact Or.inr ⟨e, hm⟩
  have cov : (L.add v α).cost v = α.D := by
    unfold Ld.cost; rw [sv]; exact if_neg cv
  have coo : ∀ m, m ≠ v → (L.add v α).cost m = L.cost m := fun m hm => by
    unfold Ld.cost; rw [so m hm]; rfl
  have hok : (L.add v α).Ok I F := by
    refine ⟨fun m β hm => ?_, fun o ho => ?_, fun u x hu => ?_, fun m β hm => ?_, fun m β hm hl => ?_, fun m β hm => ?_, fun m β hm hc => ?_,
      fun m m' hne => ?_, fun m hm => ?_, fun l hl β hβ hz m γ hm hmc => ?_⟩
    · rcases key m β hm with ⟨rfl, _⟩ | ⟨_, h1⟩
      · exact Or.inr hvU
      · exact hi.ok.host m β h1
    · obtain ⟨β, h1, h2⟩ := hi.ok.S o ho
      exact ⟨β, by rw [so o (nv o β h1)]; exact h1, h2⟩
    · have h1 := hi.ok.com u x hu
      exact ⟨by rw [so u (nv u _ h1.1)]; exact h1.1, h1.2⟩
    · rcases key m β hm with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · exact hα
      · exact hi.ok.arc m β h1
    · obtain ⟨γ, h1⟩ := Option.isSome_iff_exists.1 (hi.soft β.x hl.1)
      rw [so _ (nv _ γ h1), h1]; rfl
    · rcases key m β hm with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · exact (I.main_cost P C h F L hb _ hi _ hα hD).2
      · exact hi.ok.mz m β h1
    · rcases key m β hm with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · exact hD.trans hpf.1
      · exact hi.ok.gj m β h1 hc
    · by_cases e : m = v
      · subst e
        rw [cov, coo m' hne.symm]; exact disjoint_of_subset_left hD (hpf.2.1 m')
      · by_cases e' : m' = v
        · subst e'
          rw [cov, coo m e]; exact (disjoint_of_subset_left hD (hpf.2.1 m)).symm
        · rw [coo m e, coo m' e']; exact hi.ok.dj m m' hne
    · obtain ⟨β, h1, h2⟩ := hi.ok.ch m hm
      exact ⟨β, by rw [so m (nv m β h1)]; exact h1, h2⟩
    · have hlv : l ≠ v := fun e => cv (e ▸ hl)
      rw [so l hlv] at hβ
      rcases key m γ hm with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · rcases hα with ho | ho
        · exact I.caseK P C h.toOptimal F L hi.ok hi.acyc _ hi.lz hi.un hi.rc _ ho (hD.trans hpf.1)
            (fun m => disjoint_of_subset_left hD (hpf.2.1 m)) l hl β hβ hz
        · intro hs
          have h4 := card_lt_card hs
          rw [ho.2.2.1, I.K_card _ ho.1.1.1, I.K_card _ hz.1.1.1] at h4; omega
      · exact hi.ok.safe l hl β hβ hz m γ h1 hmc
  have hch : (L.add v α).Chs I P fun u => u = v := by
    intro l hl
    refine (hi.chs l hl).imp_right ?_
    rintro ⟨w, h1, _, h2⟩
    refine ⟨w, h1, fun e => ?_, ?_⟩
    · rcases Relation.ReflTransGen.cases_head h2 with h3 | ⟨c, ⟨β, h3, _⟩, _⟩
      · exact cv (e ▸ h3 ▸ hl)
      · exact nv w β h3 e
    · refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ h2
      obtain ⟨β, h3, h4⟩ := hxy
      exact ⟨β, by rw [so x (nv x β h3)]; exact h3, h4⟩
  have hcyc := I.cycle_main P hP C F (L.add v α) hok v hi.lz cv (by rw [sv]; rfl) hch
  refine ⟨hok, fun x hx => ?_, hch⟩
  -- a new cycle passes `v`
  have old : ∀ x y, x ≠ v → (L.add v α).Nx I F x y → L.Nx I F x y := fun x y hx h1 => by
    unfold Ld.Nx at h1 ⊢; rwa [so x hx] at h1
  have split : ∀ x y, Relation.TransGen ((L.add v α).Nx I F) x y → Relation.TransGen (L.Nx I F) x y ∨
      (Relation.ReflTransGen ((L.add v α).Nx I F) x v ∧ Relation.TransGen ((L.add v α).Nx I F) v y) := by
    intro x y hxy
    induction hxy with
    | single h1 =>
      by_cases e : x = v
      · subst e; exact Or.inr ⟨.refl, .single h1⟩
      · exact Or.inl (.single (old _ _ e h1))
    | @tail b c h1 h2 ih =>
      rcases ih with h3 | ⟨h3, h4⟩
      · by_cases e : b = v
        · subst e; exact Or.inr ⟨h1.to_reflTransGen, .single h2⟩
        · exact Or.inl (.tail h3 (old _ _ e h2))
      · exact Or.inr ⟨h3, .tail h4 h2⟩
  rcases split x x hx with h1 | ⟨h1, h2⟩
  · exact hi.acyc x h1
  · exact hcyc (Relation.TransGen.trans_left h2 h1)

/-- nobody on the walk from `v` with the new arc has been made cheap before -/
theorem main_nch (α : Arc A G) (hac : (L.add v α).Acyc I F) (m : A) (hm : (L.add v α).Reach I F v m) : m ∉ L.Ch := by
  classical
  have hvU : I.InU P v := Or.inr hi.lz
  intro hl
  have rc : (L.add v α).Reach I F m v := by
    refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ (hi.rc m hl)
    have hx : x ≠ v := by
      rintro rfl
      rcases hxy with ⟨β, h1, _⟩ | ⟨_, h1 | h1, _⟩
      · rw [hi.un] at h1; cases h1
      · exact (I.inU_facts P x hvU).2.1 h1
      · exact I.inU_not_Q P x hvU (I.inH_InQ P x h1)
    unfold Ld.Nx at hxy ⊢
    rwa [show (L.add v α).σ x = L.σ x from Function.update_of_ne hx _ _]
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 hm with e | h2
  · obtain ⟨β, h1, _⟩ := hi.ok.ch m hl
    rw [e, hi.un] at h1; cases h1
  · exact hac v (h2.trans_left rc)

/-- 6.3 (h2) and 6.4: after the arc has been added, the last giver `m` of the leg of `v`, with the exit `z = z_t`,
does not have `b_z` in its cost. (This can fail for later legs, if `m` is committed.) -/
theorem main_b (α : Arc A G) (hα : I.IsOption P v α ∨ I.IsLanding P v α) (hD : α.D ⊆ pile P hb) (m : A) (hm : (L.add v α).Reach I F v m)
    (β : Arc A G) (hβ : (L.add v α).σ m = some β) (ho : I.IsOption P m β) (hz : I.ZU P β.x)
    (hf : I.InS P m ∨ (L.add v α).Chain I P v m) : I.b β.x ∉ β.D ∧ m ∉ L.Ch := by
  classical
  have hP := h.toOptimal.max2
  have : Nonempty A := ⟨v⟩
  have h0 := (I.lemma4_9 P hP (h.ns P hP.toTT)).2
  have hvU : I.InU P v := Or.inr hi.lz
  obtain ⟨hok, hacyc, -⟩ := I.main_add P C h F L hb v hi α hα hD
  have sv : (L.add v α).σ v = some α := Function.update_self ..
  have so : ∀ m, m ≠ v → (L.add v α).σ m = L.σ m := fun m hm => Function.update_of_ne hm _ _
  have cv : v ∉ L.Ch := fun hc => by obtain ⟨β, h1, _⟩ := hi.ok.ch v hc; rw [hi.un] at h1; cases h1
  have vN : ∀ y, ¬ L.Nx I F v y := by
    rintro y (⟨β, h1, _⟩ | ⟨_, h1 | h1, _⟩)
    · rw [hi.un] at h1; cases h1
    · exact (I.inU_facts P v hvU).2.1 h1
    · exact I.inU_not_Q P v hvU (I.inH_Q P v h1)
  -- an agent of `Ch` leads to `v` also after the arc has been added
  have rc : ∀ l ∈ L.Ch, (L.add v α).Reach I F l v := fun l hl => by
    refine Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _ (hi.rc l hl)
    have hx : x ≠ v := fun e => vN y (e ▸ hxy)
    unfold Ld.Nx at hxy ⊢; rwa [so x hx]
  -- so nobody after `v` is in `Ch`
  have nCh : ∀ m, (L.add v α).Reach I F v m → m ∉ L.Ch := fun m h1 hl => by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h1 with e | h2
    · exact cv (e ▸ hl)
    · exact hacyc v (h2.trans_left (rc m hl))
  have hmC := nCh m hm
  refine ⟨fun hbD => ?_, hmC⟩
  have hmh := hok.host m β hβ
  have hzt := I.zt_facts' P _ hz.1
  have hbJ : I.b β.x ∈ J P := I.arc_cost_J P m β (Or.inl ho) hbD
  have hmC0 : C m = none := by
    cases e : C m with
    | none => rfl
    | some x =>
      exfalso
      have hl := (h.csys.com m x e).1
      rcases hf with hS | hc
      · exact I.dom_not_U P m (Or.inr (Or.inl hS)) (Or.inr hl)
      · rcases Relation.ReflTransGen.cases_tail hc with e' | ⟨y, _, γ, _, h2, h3⟩
        · subst e'
          have := (hi.ok.com _ x e).1; rw [hi.un] at this; cases this
        · have h4 := h2.1; rw [← h3] at h4
          exact I.K_ne_single m hl.1.1 _ (hl.2.symm.trans h4.2.2)
  -- a good of `K_z` in the edge
  have hreg := I.arc_region P hP m hmh β (Or.inl ho)
  obtain ⟨hhard, -⟩ := I.exits P hP m hmh β ho
  have hbT : I.b β.x ∈ β.T := by rw [ho.2.1] at hbD; exact (mem_inter.1 hbD).1
  obtain ⟨g₀, hgT, hgK⟩ : ∃ g ∈ β.T, g ∈ I.K β.x := by
    have h2 : 1 < β.T.card := by
      obtain ⟨g, h1, h2⟩ := hok.mz m β hβ
      exact one_lt_card.2 ⟨g, h1, _, hbT, fun e => disjoint_left.1 (I.zone_disj_J P m) h2 (e ▸ hbJ)⟩
    obtain ⟨g, h1, h2⟩ := exists_mem_ne h2 (I.b β.x)
    refine ⟨g, h1, ?_⟩
    have h3 := (I.mem_R _ g).1 (I.edge_sub _ hhard.1 h1)
    have h4 := disjoint_left.1 (I.edge_disj _ hhard.1) h1
    rw [hz.1.2, mem_singleton] at h4
    simp only [K, mem_insert, mem_singleton]; tauto
  obtain ⟨u', hu', hau'⟩ := hz.2
  have hzn : I.Needed P (I.a β.x) := ⟨u', hau' ▸ I.need_a u' _ (I.inU_facts P u' hu').2.2.1.2⟩
  have hfz := (F.frz β.x _ hz.1.2 hzn).2.2 hz.2
  have hzs : (L.add v α).σ β.x = none := by
    cases e : (L.add v α).σ β.x with
    | none => rfl
    | some γ =>
      rcases hok.host _ _ e with h1 | h1
      · exact absurd ⟨_, hz.1.2, hzn⟩ h1.1
      · exact absurd h1 hzt.1
  have n1 : (L.add v α).Nx I F m β.x := Or.inl ⟨β, hβ, rfl⟩
  have n2 : (L.add v α).Nx I F β.x (F.nx β.x) := Or.inr ⟨hzs, Or.inl ⟨_, hz.1.2, hzn⟩, rfl⟩
  by_cases hs : ((L.add v α).σ (F.nx β.x)).isSome
  · refine I.alone_node P hP h0 C F (L.add v α) hok hacyc β.x hz hs hbJ ⟨g₀, hgK, ?_⟩ fun m' hm' => ?_
    · rcases mem_union.1 (hreg hgT) with h1 | h1
      · right
        obtain ⟨i, h2, h3⟩ := (I.mem_zone P m g₀).1 h1
        refine ⟨i, h3, ?_⟩
        rcases Frame.desc_cases h2 with rfl | h4
        · rcases hmh with h5 | h5
          · rw [h5.2.2.1]; omega
          · exact (I.inU_card P _ h5).2
        · exact (I.inQ_card P i h4.1).le
      · exact Or.inl (I.arc_cost_J P m β (Or.inl ho) h1)
    · have h1 : Relation.TransGen ((L.add v α).Nx I F) m m' := (Relation.TransGen.head n1 (.single n2)).trans_left hm'
      have hne : m ≠ m' := fun e => hacyc m (by rw [← e] at h1; exact h1)
      have hmC' : m' ∉ L.Ch := nCh m' (hm.trans h1.to_reflTransGen)
      have hcm : (L.add v α).cost m = β.D := by unfold Ld.cost; rw [hβ]; exact if_neg hmC
      have hdj := hok.dj m m' hne
      rw [hcm] at hdj
      refine ⟨hmC', fun h2 => disjoint_left.1 hdj hbD h2, fun γ hγ hs' => ?_⟩
      have hcm' : (L.add v α).cost m' = γ.D := by unfold Ld.cost; rw [hγ]; exact if_neg hmC'
      rw [hcm'] at hdj
      have hmh' := hok.host m' γ hγ
      have harc := hok.arc m' γ hγ
      rcases mem_union.1 (hreg hgT) with h2 | h2 <;> rcases mem_union.1 (I.arc_region P hP m' hmh' γ harc (hs'.1 hgK)) with h3 | h3
      · exact disjoint_left.1 (I.zone_disj P hP m m' hmh hmh' hne) h2 h3
      · exact disjoint_left.1 (I.zone_disj_J P m) h2 (I.arc_cost_J P m' γ harc h3)
      · exact disjoint_left.1 (I.zone_disj_J P m') h3 (I.arc_cost_J P m β (Or.inl ho) h2)
      · exact disjoint_left.1 hdj h2 h3
  · have hsn : (L.add v α).σ (F.nx β.x) = none := by simpa using hs
    have hne : F.nx β.x ≠ v := fun e => by rw [e, sv] at hsn; cases hsn
    have hlz : I.Lazy P (F.nx β.x) := hfz.1.resolve_left fun h1 => by
      have := hi.soft _ h1; rw [← so _ hne, hsn] at this; cases this
    have hCn : C (F.nx β.x) = none := by
      cases e : C (F.nx β.x) with
      | none => rfl
      | some x => rw [(hok.com _ x e).1] at hsn; cases hsn
    have hgj := hok.gj m β hβ hmC0
    refine I.start_lazy P C h.toOptimal β.x _ hz hlz hfz.2 hCn (hgj hbD) g₀ hgK ?_
    rcases mem_union.1 (hreg hgT) with h1 | h1
    · rcases hmh with h2 | h2
      · exact Or.inr (Or.inr ⟨m, h2, h1⟩)
      · exact Or.inr (Or.inl ⟨m, h2, hmC0, h1⟩)
    · exact Or.inl (hgj h1)

end

end Core
end EFX.K4
