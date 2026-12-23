import Lean4k.S8.Inv
import Lean4k.S8.Cycle
import Lean4k.S8.Alone
import Lean4k.S6.Start
import Lean4k.S6.MoreCommits
import Lean4k.S6.L6_3
import Lean4k.S6.L6_2
import Lean4k.Helpers.w07.SoftAux
/-! # Loading S, the commits, and the soft agents (ALGO_TARGET4, Section 5) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

section
variable (P : State A G) (C : A → Option A) (h : I.Ctx P C) (F : I.Frame P C)
include h

/-- steps 0 and 1 -/
theorem load_init : ∃ L hb, I.Inv F L hb ∧ L.Ch = ∅ ∧ ∀ u, I.InU P u → (L.σ u).isSome → (C u).isSome := by
  classical
  have hP := h.toOptimal.max2 I
  have hC := h.csys
  have hU : ∀ {u x}, C u = some x → I.Lazy P u := fun h => (hC.com _ _ h).1
  have hSC : ∀ o, I.InS P o → C o = none := fun o ho => by
    by_contra hn
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hn
    exact I.dom_not_U P o (Or.inr (Or.inl ho)) (Or.inr (hU hx))
  have hopt : ∀ o α, F.σ o = some α → I.InS P o ∧ I.IsOption P o α ∧ α.D ⊆ I.GJ P C := fun o α ho => by
    have h1 := F.cov.ok o α ho
    refine ⟨h1.1, h1.2.1.resolve_right fun ⟨hl, hs⟩ => ?_, h1.2.2⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    exact I.K_ne_single α.x hl.1.1.1 _ ((hU hx).2.symm.trans hl.1.2.2)
  let σ : A → Option (Arc A G) := fun m => match C m with
    | some x => some ⟨x, I.T3 x, [], I.cst P m x⟩
    | none => F.σ m
  have s1 : ∀ u x, C u = some x → σ u = some ⟨x, I.T3 x, [], I.cst P u x⟩ := fun u x hx => by simp only [σ, hx]
  have s2 : ∀ u, C u = none → σ u = F.σ u := fun u hx => by simp only [σ, hx]
  have cases : ∀ m α, σ m = some α → (∃ x, C m = some x ∧ α = ⟨x, I.T3 x, [], I.cst P m x⟩) ∨ (C m = none ∧ F.σ m = some α) := by
    intro m α hm
    cases hc : C m with
    | none => exact Or.inr ⟨rfl, (s2 m hc).symm.trans hm⟩
    | some x => exact Or.inl ⟨x, rfl, (Option.some.inj ((s1 m x hc).symm.trans hm)).symm⟩
  let L : Ld A G := ⟨σ, ∅⟩
  have cst : ∀ m α, σ m = some α → L.cost m = α.D := fun m α hm => by simp [Ld.cost, L, hm]
  have cst0 : ∀ m, σ m = none → L.cost m = ∅ := fun m hm => by simp [Ld.cost, L, hm]
  have opt : ∀ m α, σ m = some α → I.IsOption P m α := fun m α hm => by
    rcases cases m α hm with ⟨x, hx, rfl⟩ | ⟨_, hx⟩
    · exact I.commit_option P hP m x (hC.com m x hx)
    · exact (hopt m α hx).2.1
  have host : ∀ m α, σ m = some α → I.InS P m ∨ I.InU P m := fun m α hm => by
    rcases cases m α hm with ⟨x, hx, rfl⟩ | ⟨_, hx⟩
    · exact Or.inr (Or.inr (hU hx))
    · exact Or.inl (hopt m α hx).1
  have dD : ∀ m m' α α', m ≠ m' → σ m = some α → σ m' = some α' → Disjoint α.D α'.D := by
    intro m m' α α' hne h1 h2
    rcases cases m α h1 with ⟨x, hx, rfl⟩ | ⟨_, hx⟩ <;> rcases cases m' α' h2 with ⟨x', hx', rfl⟩ | ⟨_, hx'⟩
    · exact hC.disj m m' x x' hne hx hx'
    · exact I.GJ_disj P C m x hx _ (hopt _ _ hx').2.2
    · exact (I.GJ_disj P C m' x' hx' _ (hopt _ _ hx).2.2).symm
    · exact F.cov.disj m m' α α' hne hx hx'
  have hok : L.Ok I F := by
    refine ⟨host, fun o ho => ?_, fun u x hx => ⟨s1 u x hx, by simp [L]⟩, fun m α hm => Or.inl (opt m α hm),
      fun m α hm hl => (I.option_not_landing P m α (opt m α hm) hl).elim, fun m α hm => ?_, fun m α hm hc => ?_, fun m m' hne => ?_,
      by simp [L], by simp [L]⟩
    · obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 (F.all o ho)
      exact ⟨α, (s2 o (hSC o ho)).trans hα, (hopt o α hα).2.1⟩
    · refine I.option_zone P hP m (host m α hm) α (opt m α hm) fun hJ => ?_
      rcases cases m α hm with ⟨x, hx, rfl⟩ | ⟨_, hx⟩
      · have hc := I.cend_card P hP m (Or.inr (hU hx))
        obtain ⟨g, hg⟩ := card_pos.1 (by omega : 0 < (P (I.cend P m)).card)
        exact (mem_J P g).1 (hJ ((hC.com m x hx).2.2.1 hg)) _ hg
      · exact I.option_S_J P hP m (hopt m α hx).1 α (hopt m α hx).2.1 hJ
    · rcases cases m α hm with ⟨x, hx, rfl⟩ | ⟨_, hx⟩
      · rw [hc] at hx; cases hx
      · exact (hopt m α hx).2.2
    · cases h1 : σ m with
      | none => rw [cst0 m h1]; exact disjoint_empty_left _
      | some α =>
        cases h2 : σ m' with
        | none => rw [cst0 m' h2]; exact disjoint_empty_right _
        | some α' => rw [cst m α h1, cst m' α' h2]; exact dD m m' α α' hne h1 h2
  -- the holder of the cost of `m`
  have hroot : ∀ m m', I.InS P m ∨ I.InU P m → I.InS P m' ∨ I.InU P m' → I.cend P m = I.cend P m' → m = m' := fun m m' h1 h2 e =>
    I.root_unique P hP.toTT m m' _ (I.desc_cend P hP m) (e ▸ I.desc_cend P hP m') (I.host_not_Q0 P m h1) (I.host_not_Q0 P m' h2)
  let hb : A → Finset G := fun i => univ.filter fun g => ∃ m α, σ m = some α ∧ i = I.cend P m ∧ g ∈ α.D
  have mhb : ∀ i g, g ∈ hb i ↔ ∃ m α, σ m = some α ∧ i = I.cend P m ∧ g ∈ α.D := by simp [hb]
  have hbe : ∀ m α, σ m = some α → hb (I.cend P m) = α.D := by
    intro m α hm
    ext g
    rw [mhb]
    refine ⟨fun ⟨m', α', h1, h2, h3⟩ => ?_, fun hg => ⟨m, α, hm, rfl, hg⟩⟩
    have := hroot m m' (host _ _ hm) (host _ _ h1) h2
    subst this; rw [hm] at h1; cases h1; exact h3
  have hb0 : ∀ i, (∀ m α, σ m = some α → i ≠ I.cend P m) → hb i = ∅ := fun i hi => eq_empty_iff_forall_notMem.2 fun g hg => by
    obtain ⟨m, α, h1, h2, _⟩ := (mhb i g).1 hg
    exact hi m α h1 h2
  have DJ : ∀ m α, σ m = some α → α.D ⊆ J P := fun m α hm => by rw [(opt m α hm).2.1]; exact inter_subset_right
  have hhold : I.Hold P L hb := by
    refine ⟨fun i g hg => ?_, fun i j hij => disjoint_left.2 fun g hg hg' => ?_, fun i hi => ?_, fun i j T hij hE => ?_, fun m g hg => ?_,
      fun m α hm _ hS => ?_, fun u hu hn i hi => hb0 i fun m α hm e => ?_⟩
    · obtain ⟨m, α, h1, _, h3⟩ := (mhb i g).1 hg
      exact DJ m α h1 h3
    · obtain ⟨m, α, h1, h2, h3⟩ := (mhb i g).1 hg
      obtain ⟨m', α', h1', h2', h3'⟩ := (mhb j g).1 hg'
      have hne : m ≠ m' := fun e => hij (by rw [h2, h2', e])
      exact disjoint_left.1 (dD m m' α α' hne h1 h1') h3 h3'
    · obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.2 hi
      obtain ⟨m, α, h1, h2, _⟩ := (mhb i g).1 hg
      rw [h2]; exact I.host_free P hP m (host m α h1)
    · by_cases hc : ∃ m α, σ m = some α ∧ i = I.cend P m
      · obtain ⟨m, α, hm, rfl⟩ := hc
        rw [hbe m α hm]
        rcases cases m α hm with ⟨x, hx, rfl⟩ | ⟨_, hx⟩
        · rw [← (Frame.commit_facts hP m x (hC.com m x hx)).2.2.2.1]
          exact (hC.com m x hx).2.1.2.2.2 j T hij.symm hE
        · have hS := (hopt m α hx).1
          have e := I.cend_one P hP m hS.2.2.1
          rw [e] at hij ⊢
          exact I.option_bundle P hP m hS α (hopt m α hx).2.1 j T hij hE
      · push Not at hc
        rw [hb0 i hc, union_empty]; exact hP.valid.v3 i j T hij hE
    · cases hm : σ m with
      | none => rw [cst0 m hm] at hg; simp at hg
      | some α => rw [cst m α hm] at hg; exact ⟨_, (mhb _ _).2 ⟨m, α, hm, rfl, hg⟩⟩
    · have h1 : (P m).card = 1 := by
        rcases hS with h | h
        · exact h.2.2.1
        · rw [h.2.2, card_singleton]
      have := hbe m α hm
      rwa [I.cend_one P hP m h1] at this
    · have := I.root_unique P hP.toTT u m i hi (e ▸ I.desc_cend P hP m) (I.host_not_Q0 P u (Or.inr hu)) (I.host_not_Q0 P m (host m α hm))
      subst this
      rw [show σ u = none from hn] at hm; cases hm
  refine ⟨L, hb, ⟨hok, hhold, fun x hx => ?_, fun l hl => by simp [L] at hl, fun g hg => ?_⟩, rfl, fun u hu hs => ?_⟩
  · obtain ⟨m, hm, hmm⟩ := I.cycle_loaded P hP C F L hok x hx
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 hm
    exact I.cycle_opt P hP C F L hok m hmm α hα (opt m α hα) (by simp [L])
  · simp only [comGoods, mem_filter, mem_univ, true_and] at hg
    obtain ⟨u, x, hx, hg⟩ := hg
    exact ⟨_, (mhb _ _).2 ⟨u, _, s1 u x hx, rfl, hg⟩⟩
  · obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 hs
    rcases cases u α hα with ⟨x, hx, _⟩ | ⟨_, hx⟩
    · rw [hx]; rfl
    · exact (I.dom_not_U P u (Or.inr (Or.inl (hopt u α hx).1)) hu).elim

/-- a soft agent has no option whose edge lies in `J` outside the commits: otherwise it moves to `K` and gets a commit -/
theorem soft_commit (v : A) (hv : I.Soft P v) (α : Arc A G) (hα : I.IsOption P v α) (hD : α.D ⊆ I.GJ P C) (hT : α.T ⊆ J P) : False := by
  classical
  have hP := h.toOptimal.max2 I
  have hC := h.csys
  have hCv : C v = none := by
    by_contra hn
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hn
    exact I.K_ne_single v hv.1.1 _ ((hC.com v x hx).1.2.symm.trans hv.2.2)
  have hTG : α.T ⊆ I.GJ P C := by rw [hα.2.1, inter_eq_left.2 hT] at hD; exact hD
  rcases hα.2.2 with ⟨_, hcl⟩ | ⟨q, _, _, _, _, a, ha, b, _, e⟩
  swap
  · exact (mem_J P a).1 (hT (by rw [e]; exact mem_insert_self _ _)) q ha
  rw [I.cend_one P hP v (by rw [hv.2.2, card_singleton])] at hcl
  obtain ⟨k, hk, hKk⟩ := I.lemma4_3 P hP _ _ hcl.2.1 hT
  have hkE : I.IsEdge k (P k) (I.K k) := by rw [hk.2.2]; exact (I.edge_b k hk.1.1 _).2 (Or.inr ⟨rfl, Or.inl hk.1⟩)
  obtain rfl : k = v := by by_contra hne; exact hcl.2.2.2 k _ hne hkE hKk
  have h3 : 3 ≤ α.T.card := by have := card_lt_card hKk; rw [I.K_card k hv.1.1] at this; omega
  obtain ⟨_, hxa, hT3⟩ := I.edge_three α.x _ α.T (hP.adm _) hcl.2.1.1 h3
  obtain ⟨P', e1, e2, hTT, hPhi, hSig, hQ⟩ := I.soft_to_lazy P C hP k hv hCv (hKk.1.trans hTG) (I.comGoods_sub P C hP hC)
  have hcs := hQ.csys I hP hTT hC
  have hP' : I.Max2 P' := ⟨hTT, fun P'' hP'' hb => hP.max P'' hP'' (by unfold Better2 at hb ⊢; rw [hPhi, hSig]; exact hb)⟩
  have hLz : I.Lazy P' k := ⟨hv.1, e1⟩
  -- the edges of the other agents have not changed
  have hcl' : ∀ y T', y ≠ k → I.IsEdge y (P' y) T' → ¬ T' ⊂ α.T := fun y T' hy hE => hcl.2.2.2 y T' hy (e2 y hy ▸ hE)
  have hce : I.cend P' k = k := by
    by_contra hne
    have hch := (I.chainEnd_cend P' hP' k).1
    rcases Relation.ReflTransGen.cases_head hch with e | ⟨c, hc, _⟩
    · exact hne e.symm
    · obtain ⟨hc1, hc2⟩ := I.nextC_some P' k c hc
      refine hcl' c (I.E P' c) hc1.2.2.1 ((I.tab_edge _ _ _ hc1.2.1.1).2 rfl) ?_
      rw [hc2, e1]; exact hKk
  have hcom : I.IsCommit P' k α.x := by
    refine ⟨hLz, ?_, ?_⟩
    · rw [hce, ← hT3]
      refine ⟨hcl.1, ⟨by rw [e2 _ hcl.1]; exact hcl.2.1.1, fun ⟨hs, _⟩ => hcl.2.1.2 ?_⟩, fun g hg => ?_, hcl'⟩
      · have := hs.2.2; rw [e2 _ hcl.1, hxa] at this
        exact (I.ne_ab α.x (singleton_injective this)).elim
      · by_cases hgK : g ∈ I.K k
        · rw [e1]; exact mem_union_left _ hgK
        · refine mem_union_right _ ((mem_J P' g).2 fun i hi => ?_)
          by_cases ei : i = k
          · rw [ei, e1] at hi; exact hgK hi
          · rw [e2 i ei] at hi; exact (mem_J P g).1 (hT hg) i hi
    · rw [hce, e1, ← hT3]; exact hKk
  refine I.one_more P P' C h.toOptimal hTT hPhi hSig hcs.1 k α.x hCv hcom fun u y hu => ?_
  rw [hcs.2 u y hu]
  refine I.GJ_disj P C u y hu _ (Subset.trans ?_ hTG)
  rw [hT3]; exact sdiff_subset

/-- step 2 -/
theorem load_soft (L : Ld A G) (hb : A → Finset G) (hi : I.Inv F L hb) (hc : L.Ch = ∅) (v : A) (hv : I.Soft P v) (hn : L.σ v = none) :
    ∃ α hb', I.Inv F (L.add v α) hb' := by
  classical
  have hP := h.toOptimal.max2 I
  have : Nonempty A := ⟨v⟩
  have hvU : I.InU P v := Or.inl hv
  obtain ⟨p1, p2, p3⟩ := I.pile_facts P C F L hb hi
  have pJ : pile P hb ⊆ J P := sdiff_subset
  have hv0 : hb v = ∅ := hi.hold.un v hvU hn v Relation.ReflTransGen.refl
  have hCv : C v = none := by
    by_contra hne
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    rw [(hi.ok.com v x hx).1] at hn; cases hn
  have h1v : (P v).card = 1 := by rw [hv.2.2, card_singleton]
  -- the arc
  have harc : ∃ α : Arc A G, (I.IsOption P v α ∨ I.IsLanding P v α) ∧ α.D ⊆ pile P hb ∧ (I.IsLanding P v α → (L.σ α.x).isSome) := by
    have hN : ∀ j, j ∉ (univ.filter fun j => I.Soft P j ∧ j ≠ v ∧ L.σ j = none) → I.Soft P j → j ≠ v → (L.σ j).isSome := by
      intro j hj h1 h2
      simp only [mem_filter, mem_univ, true_and, not_and] at hj
      exact Option.isSome_iff_ne_none.2 (hj h1 h2)
    rcases I.lemma6_3' P hP (h.ns P h.tt) v (Or.inr hvU) (pile P hb) hb pJ p3 (hi.hold.un v hvU hn) hi.hold.fr hi.hold.ok
        (univ.filter fun j => I.Soft P j ∧ j ≠ v ∧ L.σ j = none) (fun j hj => by
          simp only [mem_filter, mem_univ, true_and] at hj
          exact ⟨hj.1, hj.2.1, hi.hold.un j (Or.inl hj.1) hj.2.2 j Relation.ReflTransGen.refl⟩) with
      ⟨α, hα, hD⟩ | ⟨α, hα, hD, hx⟩ | ⟨j, hj, hjN, hjv, hK⟩
    · exact ⟨α, Or.inl hα, hD, fun hl => (I.option_not_landing P v α hα hl).elim⟩
    · refine ⟨α, Or.inr hα, hD, fun _ => ?_⟩
      rcases hx with hx | hx
      · exact hN _ hx hα.1 hα.2.1
      · have := hx.2
        rw [I.cend_one P hP v h1v, hv.2.2] at this
        exact (I.K_ne_single α.x hα.1.1.1 _ this).elim
    · exact (I.alone_self P hP h.nonempty_base.2 C F L hi.ok hi.acyc j hj (hN j hjN hj hjv) (hK.trans pJ)
        (fun m => disjoint_of_subset_left hK (p2 m)) hi.chs).elim
  obtain ⟨α, hα, hD, hlx⟩ := harc
  have hDJ := hD.trans pJ
  have hTJ : I.IsOption P v α → ¬ α.T ⊆ J P := fun h1 h2 => I.soft_commit P C h v hv α h1 (hD.trans p1) h2
  have u1 : (L.add v α).σ v = some α := Function.update_self ..
  have u2 : ∀ m, m ≠ v → (L.add v α).σ m = L.σ m := fun m hm => Function.update_of_ne hm ..
  have uC : (L.add v α).Ch = ∅ := hc
  have hne : ∀ m, (L.σ m).isSome → m ≠ v := fun m hm e => by rw [e, hn] at hm; cases hm
  have mono : ∀ m, (L.σ m).isSome → ((L.add v α).σ m).isSome := fun m hm => by rw [u2 m (hne m hm)]; exact hm
  have cs : ∀ m β, (L.add v α).σ m = some β → (m = v ∧ β = α) ∨ (m ≠ v ∧ L.σ m = some β) := fun m β hm => by
    by_cases e : m = v
    · subst e; rw [u1] at hm; exact Or.inl ⟨rfl, (Option.some.inj hm).symm⟩
    · rw [u2 m e] at hm; exact Or.inr ⟨e, hm⟩
  have cv : (L.add v α).cost v = α.D := by unfold Ld.cost; rw [u1, uC]; simp
  have cm : ∀ m, m ≠ v → (L.add v α).cost m = L.cost m := fun m hm => by unfold Ld.cost; rw [u2 m hm]; rfl
  have hok : (L.add v α).Ok I F := by
    refine ⟨fun m β hm => ?_, fun o ho => ?_, fun u x hx => ?_, fun m β hm => ?_, fun m β hm hl => ?_, fun m β hm => ?_, fun m β hm hcm => ?_,
      fun m m' hmm => ?_, fun m hm => ?_, fun l hl => ?_⟩
    · rcases cs m β hm with ⟨rfl, _⟩ | ⟨_, hm⟩
      · exact Or.inr hvU
      · exact hi.ok.host m β hm
    · obtain ⟨β, h1, h2⟩ := hi.ok.S o ho
      exact ⟨β, by rw [u2 o (hne o (by rw [h1]; rfl))]; exact h1, h2⟩
    · have h1 := hi.ok.com u x hx
      exact ⟨by rw [u2 u (hne u (by rw [h1.1]; rfl))]; exact h1.1, h1.2⟩
    · rcases cs m β hm with ⟨rfl, rfl⟩ | ⟨_, hm⟩
      · exact hα
      · exact hi.ok.arc m β hm
    · rcases cs m β hm with ⟨rfl, rfl⟩ | ⟨_, hm⟩
      · exact mono _ (hlx hl)
      · exact mono _ (hi.ok.tl m β hm hl)
    · rcases cs m β hm with ⟨rfl, rfl⟩ | ⟨_, hm⟩
      · rcases hα with h1 | h1
        · exact I.option_zone P hP m (Or.inr hvU) β h1 (hTJ h1)
        · obtain ⟨g, hg⟩ := (I.landing_cost P hP m (Or.inr hvU) β h1).2.2.2
          exact ⟨g, mem_inter.1 hg⟩
      · exact hi.ok.mz m β hm
    · rcases cs m β hm with ⟨rfl, rfl⟩ | ⟨_, hm⟩
      · exact hD.trans p1
      · exact hi.ok.gj m β hm hcm
    · by_cases e : m = v <;> by_cases e' : m' = v
      · exact absurd (e.trans e'.symm) hmm
      · rw [e, cv, cm m' e']; exact disjoint_of_subset_left hD (p2 m')
      · rw [e', cv, cm m e]; exact (disjoint_of_subset_left hD (p2 m)).symm
      · rw [cm m e, cm m' e']; exact hi.ok.dj m m' hmm
    · rw [uC] at hm; simp at hm
    · rw [uC] at hl; simp at hl
  have hdh : ∀ i, Disjoint α.D (hb i) := fun i => disjoint_left.2 fun g hg hg' =>
    (mem_sdiff.1 (hD hg)).2 (mem_biUnion.2 ⟨i, mem_univ i, hg'⟩)
  let hb' : A → Finset G := Function.update hb v α.D
  have b1 : hb' v = α.D := Function.update_self ..
  have b2 : ∀ i, i ≠ v → hb' i = hb i := fun i hi => Function.update_of_ne hi ..
  have up : ∀ g, (∃ i, g ∈ hb i) → ∃ i, g ∈ hb' i := fun g ⟨i, hg⟩ =>
    ⟨i, by rw [b2 i fun e => by rw [e, hv0] at hg; simp at hg]; exact hg⟩
  have hhold : I.Hold P (L.add v α) hb' := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i h1 => ?_, fun i j T hij hE => ?_, fun m g hg => ?_, fun m β hm _ hS => ?_, fun u hu hun i hid => ?_⟩
    · by_cases e : i = v
      · rw [e, b1]; exact hDJ
      · rw [b2 i e]; exact hi.hold.sub i
    · by_cases e : i = v <;> by_cases e' : j = v
      · exact absurd (e.trans e'.symm) hij
      · rw [e, b1, b2 j e']; exact hdh j
      · rw [e', b1, b2 i e]; exact (hdh i).symm
      · rw [b2 i e, b2 j e']; exact hi.hold.dj i j hij
    · by_cases e : i = v
      · rw [e]; exact hv.2.1
      · rw [b2 i e] at h1; exact hi.hold.fr i h1
    · by_cases e : i = v
      · subst e; rw [b1]; exact I.soft_bundle P hP i hv α hα hTJ j T hij hE
      · rw [b2 i e]; exact hi.hold.ok i j T hij hE
    · by_cases e : m = v
      · rw [e, cv] at hg; exact ⟨v, by rw [b1]; exact hg⟩
      · rw [cm m e] at hg; exact up g (hi.hold.cov m g hg)
    · rcases cs m β hm with ⟨rfl, rfl⟩ | ⟨e, hm⟩
      · exact b1
      · rw [b2 m e]; exact hi.hold.own m β hm (by rw [hc]; simp) hS
    · have huv : u ≠ v := fun e => by rw [e, u1] at hun; cases hun
      rw [u2 u huv] at hun
      have hiv : i ≠ v := fun e => huv (I.root_unique P hP.toTT u v v (e ▸ hid) Relation.ReflTransGen.refl
        (I.host_not_Q0 P u (Or.inr hu)) (I.host_not_Q0 P v (Or.inr hvU)))
      rw [b2 i hiv]; exact hi.hold.un u hu hun i hid
  refine ⟨α, hb', hok, hhold, ?_, fun l hl => ?_, fun g hg => up g (hi.gj g hg)⟩
  · refine I.acyc_of hP (L.add v α) L hok uC hi.acyc (fun x hx => u2 x (hne x hx)) fun m β hm hl => ?_
    rcases cs m β hm with ⟨rfl, rfl⟩ | ⟨_, hm⟩
    · exact hlx hl
    · exact hi.ok.tl m β hm hl
  · rw [uC] at hl; simp at hl
end

end Core
end EFX.K4
