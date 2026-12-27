import Lean4k.MainAgents.Edge
/-! # The main agents: Step 3 of Proposition 7.3 (no conflict with released agents) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable {I : Core A G} {P : State A G} {C : A → Option (A × G)} {s : A → A} {l : Ld A G} {H : A → Finset G} {v x : A} {Y T : Finset G} {g : G}

/-- if `B_v ⊄ T`, then a pair agent `v` keeps a good -/
theorem Choice.keeps (hB : ¬ (I.Pair P v ∧ P v ⊆ T)) (hp : I.Pair P v) : ∃ k ∈ P v, k ∉ T := by
  by_contra h; push Not at h; exact hB ⟨hp, h⟩

/-- **Step 3** -/
theorem Stage.step3 (S : I.Stage P C s l H v) (U : I.Setup P C s) (K : I.Choice P H v Y g T x) (hB : ¬ (I.Pair P v ∧ P v ⊆ T)) :
    ∀ m ∈ l.R, I.Leader P (l.ex m) → ¬ I.K (l.ex m) ⊂ T := by
  classical
  by_contra hcon
  push Not at hcon
  have hP := U.opt.maximal
  have hreg := hP.toRegular
  have st := hreg.valid.toIsState
  have L := S.M.L
  have hvA := S.act
  have hvF := S.main.free
  -- the leaders `f`, and the last one on the walk
  let F : A → Prop := fun f => ∃ m ∈ l.R, l.ex m = f ∧ I.Leader P f ∧ I.K f ⊂ T
  have h1 : ∃ n f, F f ∧ (∀ i, i < n → I.Act P l ((nx s l)^[i] f)) ∧ (nx s l)^[n] f = v := by
    obtain ⟨m, hm, hl, hK⟩ := hcon
    have hmv : m ≠ v := fun e => S.out (e ▸ L.rel hm)
    have hw := ((S.reach m hm).first hmv).2
    rw [nx_load (L.rel hm)] at hw
    obtain ⟨n, h2, h3⟩ := hw
    exact ⟨n, _, ⟨m, hm, rfl, hl, hK⟩, h2, h3⟩
  obtain ⟨n₀, hn₀, hmin⟩ : ∃ n, (∃ f, F f ∧ (∀ i, i < n → I.Act P l ((nx s l)^[i] f)) ∧ (nx s l)^[n] f = v) ∧
      ∀ n' < n, ¬ ∃ f, F f ∧ (∀ i, i < n' → I.Act P l ((nx s l)^[i] f)) ∧ (nx s l)^[n'] f = v :=
    ⟨Nat.find h1, Nat.find_spec h1, fun n' h => Nat.find_min h1 h⟩
  obtain ⟨f, ⟨m₀, hm₀, hmf, hl, hK⟩, hact₀, hend⟩ := hn₀
  have hlast : ∀ i, 0 < i → i ≤ n₀ → ¬ F ((nx s l)^[i] f) := fun i h0 hi hF => by
    refine hmin (n₀ - i) (by omega) ⟨_, hF, fun j hj => ?_, ?_⟩
    · rw [← Function.iterate_add_apply]; exact hact₀ _ (by omega)
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]; exact hend
  have hfv : f ≠ v := fun e => hvF (e ▸ hl.frozen)
  have hreach : I.Reach P s l f v := ⟨n₀, hact₀, hend⟩
  -- the edge `T` has three goods
  have hKc := I.K_card f hl.1.1
  have hT3 : T.card = 3 := by
    have := card_lt_card hK; have := I.edge_card _ _ _ (hreg.adm x) K.edge; omega
  obtain ⟨eT, ePx⟩ := (I.edges_c x _ _ (hreg.adm x) K.edge).2.2 hT3
  obtain ⟨e, he, heK⟩ := exists_of_ssubset hK
  have hTe : insert e (I.K f) = T := eq_of_subset_of_card_le (insert_subset he hK.1) (by rw [card_insert_of_notMem heK, hKc, hT3])
  have hxf : x ≠ f := fun h => by
    have hb := (hl.edge_mem T (h ▸ K.edge)).1
    have h2 := (L.rels m₀ hm₀).2.1
    rw [hmf, hl.tm_eq] at h2
    rcases mem_union.1 (K.sub_J hb) with h3 | h3
    · exact S.out (I.unique_holder P st h2 h3 ▸ L.rel hm₀)
    · exact (mem_J P _).1 h3 _ h2
  -- the run
  obtain ⟨n, P', e', hact, R⟩ := L.close hP U.suc hreach hvA hfv (I.K f) (hK.1.trans K.sub_J) (fun z T' hz hE hss => K.min z T' hz hE (hss.trans hK))
    (fun _ hp => by obtain ⟨k, h1, h2⟩ := Choice.keeps hB hp; exact ⟨k, h1, fun h => h2 (hK.1 h)⟩)
    (fun z _ hz => disjoint_of_subset_left hK.1 (K.gift S hreg z hz)) (Or.inr (Or.inl ⟨hl, Or.inr rfl⟩))
    (fun _ h => absurd h (I.K_ne_single f hl.1.1 _))
    (fun z _ _ hlz hss => by have := card_lt_card hss; rw [hKc, I.K_card _ hlz.1.1] at this; omega)
  have hvlz : I.Lazy P v := S.main.1.resolve_right fun hp => R.no_pair hP U.suc n (by omega) (e' ▸ hp)
  have hn : n ≤ n₀ := by
    by_contra h; exact hvA (hend ▸ hact n₀ (by omega))
  obtain ⟨hR', hSig, hM⟩ := R.main hP U.suc
  have X := R.exchange hP U.suc
  have H0 : wH I P s l f (I.K f) 0 = I.K f := rfl
  have pf : P' f = I.K f := (hM 0 (by omega)).2.trans H0
  have re : ∀ i, i ≤ n → I.Reach P s l f ((nx s l)^[i] f) := fun i hi => ⟨i, fun j hj => hact j (by omega), rfl⟩
  have hd : ∀ i, i < n → Disjoint T (wH I P s l f (I.K f) (i + 1)) := fun i hi => by rw [wH_succ]; exact K.gift S hreg _ (hact i hi)
  -- a leader of the run other than `f` that receives its second good
  have hgb : ∀ i, i < n → I.Leader P ((nx s l)^[i + 1] f) → wH I P s l f (I.K f) (i + 1) = {I.b ((nx s l)^[i + 1] f)} →
      (nx s l)^[i] f ∈ l.R ∧ l.ex ((nx s l)^[i] f) = (nx s l)^[i + 1] f := fun i hi hl' h => by
    rw [wH_succ] at h
    rw [Function.iterate_succ_apply'] at hl' h ⊢
    have h2 := L.gives_b hreg U.suc (hact i hi) hl' h
    exact ⟨h2, (nx_load (L.rel h2)).symm⟩
  -- the commits of `C`
  have hTm : ∀ m x₁ e₁, C m = some (x₁, e₁) → m ∈ l.L ∧ m ∉ l.R ∧ I.gift P l m = insert e₁ (P m) ∧ l.T m = insert e₁ (P m) := fun m x₁ e₁ hc => by
    have hf := L.full m (.com m (by rw [hc]; simp))
    exact ⟨hf.1, hf.2.1, by rw [gift_load hf.1 hf.2.1, (hf.2.2.1 _ _ hc).2], (hf.2.2.1 _ _ hc).2⟩
  have hC' : I.CSys P' C := by
    refine I.commits_survive hP U.suc R C U.com fun m x₁ e₁ hc => ?_
    obtain ⟨a1, a2, a3, a4⟩ := hTm m x₁ e₁ hc
    have nm : ∀ j, j < n + 1 → (nx s l)^[j] f ≠ m := fun j hj hjm => by
      have h2 := L.gift_run hP U.suc R (e' ▸ hvA) (hjm ▸ re j (by omega)) a1 a2
      have h3 := ((U.com.com m x₁ e₁ hc).shape hreg).2.2.1
      rw [← a4, h2.2, I.K_card _ h2.1.1.1] at h3; omega
    refine ⟨nm, fun j hj => ?_, fun j hj hlj hb => ?_⟩
    · rcases j with _ | j
      · rw [H0, ← a3]; exact disjoint_of_subset_left hK.1 (K.gift S hreg m (Or.inl a1))
      · rw [wH_succ, ← a3]; exact L.gift_disj hreg _ _ (hact j (by omega)) (Or.inl a1) (nm j (by omega))
    · rcases j with _ | j
      · exact absurd hb (I.K_ne_single f hl.1.1 _)
      · obtain ⟨h2, h3⟩ := hgb j (by omega) hlj hb
        rw [← a4]
        have := (L.rels _ h2).2.2
        simp only [h3] at this
        exact this hlj m a1 a2
  -- `x` has not moved
  have hxm : ∀ j, j < n + 1 → (nx s l)^[j] f ≠ x := fun j hj hjx => by
    rcases j with _ | j
    · exact hxf hjx.symm
    have hdj := hd j (by omega)
    have hb : I.b x ∈ T := by rw [eT]; simp [T3]
    have hcK : I.c x ∈ I.K x ∧ I.c x ∈ T := ⟨by simp [Core.K], by rw [eT]; simp [T3]⟩
    have hk := (hM (j + 1) hj).1
    unfold Kind at hk
    simp only [hjx] at hk
    rcases hk with ⟨_, h2 | h2⟩ | ⟨h2 | h2, _⟩ | ⟨h2, _⟩
    · rw [h2] at hdj; exact disjoint_left.1 hdj hb (mem_singleton_self _)
    · rw [h2] at hdj; exact disjoint_left.1 hdj hcK.2 hcK.1
    · exact I.ne_ab _ (singleton_injective (ePx.symm.trans h2.2.2))
    · exact I.K_ne_single _ h2.1.1 _ (h2.2.symm.trans ePx)
    · exact I.ne_ab _ (singleton_injective (ePx.symm.trans h2.2.2))
  have ex : P' x = P x := R.out x hxm
  have hflz : I.Lazy P' f := ⟨hl.1, pf⟩
  have hnn : ∀ a ∈ T, ¬ I.Needed P a := fun a ha => I.not_needed P hreg.valid v hvF a (K.sub_J ha)
  -- the new commit
  have hcom : I.IsCommit P' f x e := by
    refine ⟨Or.inl hflz, (mem_J P' e).2 fun z hz => ?_, hxf, by rw [pf, hTe, ex]; exact K.edge, fun y T' hy hE' hss => ?_, fun hp => absurd hflz hp.2.2⟩
    · by_cases hzr : ∃ j, j < n + 1 ∧ (nx s l)^[j] f = z
      · obtain ⟨j, hj, rfl⟩ := hzr
        rw [(hM j hj).2] at hz
        rcases j with _ | j
        · exact heK hz
        · exact disjoint_left.1 (hd j (by omega)) he hz
      · push Not at hzr
        rw [R.out z hzr] at hz
        rcases mem_union.1 (K.sub_J he) with h2 | h2
        · exact hzr n (by omega) (e'.trans (I.unique_holder P st h2 hz))
        · exact (mem_J P e).1 h2 z hz
    · rw [pf, hTe] at hss
      by_cases hyr : ∃ j, j < n + 1 ∧ (nx s l)^[j] f = y
      swap
      · push Not at hyr
        rw [R.out y hyr] at hE'
        exact K.min y T' (fun h => hyr n (by omega) (e'.trans h.symm)) hE' hss
      obtain ⟨j, hj, rfl⟩ := hyr
      have two : ∀ a : G, T' ≠ {a} := fun a h => by
        rw [h] at hE' hss
        exact hnn a (hss.1 (mem_singleton_self a)) (X.need hreg a _ hE')
      have hk := hM j hj
      rw [hk.2] at hE'
      rcases j with _ | j
      · exact hy rfl
      rcases hk.1 with ⟨hlj, h2 | h2⟩ | ⟨h', h2, _⟩ | ⟨h', h2⟩
      · obtain ⟨h3, h4⟩ := hgb j (by omega) hlj h2
        rw [h2, I.edge_b _ hlj.1.1] at hE'
        rcases hE' with h5 | h5
        · exact two _ h5
        · exact hlast (j + 1) (by omega) (by omega) ⟨_, h3, h4, hlj, h5.1 ▸ hss⟩
      · rw [h2, I.edge_lazy _ hlj.1] at hE'; exact two _ hE'
      · have hm : I.Mild ((nx s l)^[j + 1] f) := h'.elim (·.1) (·.1)
        have h2' : 2 ≤ T'.card := by
          have := card_pos.2 (I.edge_nonempty _ _ _ hE')
          by_contra hne
          obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : T'.card = 1)
          exact two a ha
        rw [h2] at hE'
        obtain ⟨b1, k, hk⟩ := I.edge_mild_a _ T' hm hE' h2'
        rw [mem_inter] at hk
        -- `T'` meets the old base, so the agent is `v`
        have hyv : (nx s l)^[j + 1] f = v := by
          obtain ⟨a, ha, ha'⟩ : ∃ a ∈ T', a ∈ P ((nx s l)^[j + 1] f) := by
            rcases h' with h' | h'
            exacts [⟨_, b1, by rw [h'.2.2]; exact mem_singleton_self _⟩, ⟨k, hk.1, by rw [h'.2]; exact hk.2⟩]
          rcases mem_union.1 (K.sub_J (hss.1 ha)) with h3 | h3
          exacts [I.unique_holder P st ha' h3, absurd ha' ((mem_J P a).1 h3 _)]
        simp only [hyv] at hE' hm
        have ha := I.edge_adm v _ _ (I.adm_a v) hE'
        have h3 := I.own_a P hP v hvF T' ha (hss.1.trans K.sub_J) (by have := card_lt_card hss; omega)
        have h4 := I.P2 v _ _ (I.adm_a v) hE' fun h => I.ne_ab v (singleton_injective h.2.1)
        have h5 := I.phi_mild v hm
        rw [hvlz.2] at h3; omega
      · rw [h2, I.edge_lazy _ h'.1] at hE'; exact two _ hE'
  have hnone : C f = none := by
    by_contra h
    obtain ⟨⟨x₁, e₁⟩, h⟩ := Option.ne_none_iff_exists'.1 h
    exact ((U.com.com f x₁ e₁ h).shape hreg).2.2.2 hl.frozen
  have hC2 := hC'.add hcom fun m x₁ e₁ hc h => by
    obtain ⟨a1, _, a3, _⟩ := hTm m x₁ e₁ hc
    exact disjoint_left.1 (K.gift S hreg m (Or.inl a1)) he (by rw [a3, h]; exact mem_insert_self _ _)
  have h2 := I.nC_le_gam P' _ hC2
  rw [nC_add C f _ hnone] at h2
  have := U.num
  exact U.opt.max P' hR' (Or.inr ⟨hSig.symm, Or.inl (by omega)⟩)

end Core
end EFX.K4
