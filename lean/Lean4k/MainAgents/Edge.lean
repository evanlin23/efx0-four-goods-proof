import Lean4k.MainAgents.Second
/-! # The main agents: Steps 1 and 2 of Proposition 7.3 (an edge for `v`, and releasing `v` at once) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core

/-- what is fixed in Sections 6 and 7: a regular state with the largest key, a commit system with `γ` commits, and the choice `s` -/
structure Setup (I : Core A G) (P : State A G) (C : A → Option (A × G)) (s : A → A) : Prop where
  opt : I.Optimal P
  com : I.CSys P C
  num : nC C = I.gam P
  suc : I.Succ P s

/-- a loading as in Proposition 7.3, and a main agent `v` that is not loaded and that is reached by all released agents -/
structure Stage (I : Core A G) (P : State A G) (C : A → Option (A × G)) (s : A → A) (l : Ld A G) (H : A → Finset G) (v : A) : Prop where
  M : I.MLoad P C s l
  hold : I.Hold P C l H
  main : I.Main P C v
  out : v ∉ l.L
  reach : ∀ m ∈ l.R, I.Reach P s l m v

/-- the choice of Step 1: the set `Y` with the last good `g`, and the edge `T` of `x` -/
structure Choice (I : Core A G) (P : State A G) (H : A → Finset G) (v : A) (Y : Finset G) (g : G) (T : Finset G) (x : A) : Prop where
  pileY : Y ⊆ pile P H
  gY : g ∈ Y
  last : ∀ y T', y ≠ v → I.IsEdge y (P y) T' → ¬ T' ⊂ P v ∪ Y.erase g
  sub : T ⊆ P v ∪ Y
  ne : x ≠ v
  edge : I.IsEdge x (P x) T
  min : ∀ y T', y ≠ v → I.IsEdge y (P y) T' → ¬ T' ⊂ T
  meet : ∃ g₀ ∈ T, g₀ ∈ P v
  nocom : ∀ e ∈ Y, T = insert e (P v) → I.Pair P v ∧ I.Leader P x

variable {I : Core A G} {P : State A G} {C : A → Option (A × G)} {s : A → A} {l : Ld A G} {H : A → Finset G} {v x : A} {Y T : Finset G} {g : G}

theorem Main.free (h : I.Main P C v) : I.Free P v := h.1.elim (·.free) (·.free)
theorem Main.not_soft (h : I.Main P C v) : ¬ I.Soft P v := fun h' => h.not_small h'.small
theorem Stage.act (S : I.Stage P C s l H v) : ¬ I.Act P l v := fun h => h.elim S.out S.main.free
theorem Stage.main_card (S : I.Stage P C s l H v) (hP : I.Regular P) : (P v).card = 2 := S.main.1.elim (·.card) fun h => (h.facts hP).1

theorem K_not_single {w : A} (h : I.Mild w) (g : G) : ¬ I.K w ⊂ {g} := fun hss => by
  have := card_lt_card hss; rw [I.K_card w h.1] at this; simp at this

/-- **Step 1** -/
theorem Stage.step1 (S : I.Stage P C s l H v) (U : I.Setup P C s) (hns : ¬ I.HasSplit P) : ∃ Y g T x, I.Choice P H v Y g T x := by
  classical
  have hP := U.opt.maximal
  have hreg := hP.toRegular
  have L := S.M.L
  have pJ : pile P H ⊆ J P := filter_subset _ _
  have Hv : H v = ∅ := S.hold.out v S.out
  have h1 : ∃ y T, y ≠ v ∧ I.IsEdge y (P y) T ∧ T ⊂ P v ∪ pile P H := by
    by_contra hno
    push Not at hno
    have hd : ∀ j, Disjoint (pile P H) (H j) := fun j => disjoint_left.2 fun g hg hg' => ((mem_pile P H g).1 hg).2 j hg'
    refine hns (I.split_of P hreg.valid.toIsState (fun i => if i = v then pile P H else H i) (fun i j hij => ?_) (fun i => ?_) (fun g hg => ?_)
      fun i j T hij hE => ?_)
    · by_cases hi : i = v
      · rw [if_pos hi, if_neg fun e => hij (hi.trans e.symm)]; exact hd j
      · by_cases hj : j = v
        · rw [if_neg hi, if_pos hj]; exact (hd i).symm
        · rw [if_neg hi, if_neg hj]; exact S.hold.disj i j hij
    · by_cases hi : i = v
      · rw [if_pos hi]; exact pJ
      · rw [if_neg hi]; exact S.hold.sub i
    · by_cases hp : g ∈ pile P H
      · exact ⟨v, by rw [if_pos rfl]; exact hp⟩
      · rw [mem_pile] at hp; push Not at hp
        obtain ⟨i, hi⟩ := hp hg
        exact ⟨i, by rw [if_neg fun e => by subst e; rw [Hv] at hi; simp at hi]; exact hi⟩
    · by_cases hi : i = v
      · subst hi; rw [if_pos rfl]; exact hno j T (Ne.symm hij) hE
      · rw [if_neg hi]; exact S.hold.l1 i j T (Ne.symm hij) hE
  obtain ⟨Y, hY, hYm⟩ := exists_min_image ((pile P H).powerset.filter fun Y => ∃ y T, y ≠ v ∧ I.IsEdge y (P y) T ∧ T ⊂ P v ∪ Y) card
    ⟨pile P H, mem_filter.2 ⟨mem_powerset_self _, h1⟩⟩
  rw [mem_filter, mem_powerset] at hY
  obtain ⟨hYp, hYe⟩ := hY
  have hYn : Y.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl
    obtain ⟨y, T, h2, h3, h4⟩ := hYe
    rw [union_empty] at h4; exact hreg.valid.v3 v y T (Ne.symm h2) h3 h4
  obtain ⟨g, hg⟩ := hYn
  obtain ⟨x, T, hx, hE, hT, hmin⟩ := exists_min_edge v _ hYe
  have hTp : T ⊆ P v ∪ pile P H := hT.1.trans (union_subset_union subset_rfl hYp)
  refine ⟨Y, g, T, x, hYp, hg, fun y T' h2 h3 h4 => ?_, hT.1, hx, hE, hmin, ?_, fun e he hTe => ?_⟩
  · have := hYm (Y.erase g) (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hYp), y, T', h2, h3, h4⟩)
    have := card_erase_lt_of_mem hg; omega
  · by_contra hno
    have hTZ : T ⊆ pile P H := fun a ha => (mem_union.1 (hTp ha)).resolve_left fun h => hno ⟨a, ha, h⟩
    rcases loose_edges hP U.suc x T hE (hTZ.trans pJ) with ⟨h, e⟩ | ⟨j, hj, hjT⟩
    · rw [e] at hTZ
      obtain ⟨m, a1, a2, a3, a4⟩ := S.M.soft_end hreg x h (L.land_none hreg S.out ((hTZ.trans pJ).trans subset_union_right))
      exact L.soft_takes hP U.suc S.M.ac S.hold x h hTZ m a3 a1 a2 a4
    · exact hmin j _ (fun e => S.main.not_soft (e ▸ hj)) hj.edge_K hjT
  · by_contra hno
    have hc : I.IsCommit P v x e := by
      refine ⟨S.main.1, pJ (hYp he), hx, hTe ▸ hE, fun y T' h2 h3 => hTe ▸ hmin y T' h2 h3, fun h2 h3 => hno ⟨h2, h3⟩⟩
    have h2 := U.com.add hc fun m' x' e' h3 h4 => commit_held L U.com S.hold h3 (h4 ▸ hYp he)
    have h3 := I.nC_le_gam P _ h2
    rw [nC_add C v _ (by by_contra h; exact S.main.2 (.com v h))] at h3
    have := U.num; omega

theorem Choice.sub_pile (K : I.Choice P H v Y g T x) : T ⊆ P v ∪ pile P H := K.sub.trans (union_subset_union subset_rfl K.pileY)
theorem Choice.sub_J (K : I.Choice P H v Y g T x) : T ⊆ P v ∪ J P := K.sub_pile.trans (union_subset_union subset_rfl (filter_subset _ _))
theorem Choice.two (K : I.Choice P H v Y g T x) (hP : I.Regular P) (hv : I.Free P v) : 2 ≤ T.card := I.two_goods P hP.valid v hv x T K.edge K.sub_J
theorem Choice.gift (K : I.Choice P H v Y g T x) (S : I.Stage P C s l H v) (hP : I.Regular P) (z : A) (hz : I.Act P l z) :
    Disjoint T (I.gift P l z) := S.M.L.pile_gift hP S.hold S.act K.sub_pile z hz

/-- no gift strictly contains `K_w` if no edge that is given does -/
theorem Load.no_K (L : I.Load P C l) {w : A} (hw : I.Mild w) (h : ∀ m ∈ l.L, m ∉ l.R → ¬ I.K w ⊂ l.T m) (z : A) (hz : I.Act P l z) :
    ¬ I.K w ⊂ I.gift P l z := by
  rcases hz with h1 | h1
  · by_cases hr : z ∈ l.R
    · rw [gift_rel hr]; exact K_not_single hw _
    · rw [gift_load h1 hr]; exact h z h1 hr
  · rw [L.gift_frozen h1]
    obtain ⟨g, hg, _⟩ := h1
    rw [hg]; exact K_not_single hw _

theorem single_ok (g : G) (z : A) (T : Finset G) (h : I.IsEdge z (P z) T) : ¬ T ⊂ {g} := fun hss => by
  have h1 := card_lt_card hss; have h2 := card_pos.2 (I.edge_nonempty _ _ _ h); rw [card_singleton] at h1; omega

/-- **Step 2** -/
theorem Stage.step2 (S : I.Stage P C s l H v) (U : I.Setup P C s) (K : I.Choice P H v Y g T x) (hp : I.Pair P v) (hB : P v ⊆ T) :
    I.Modest P C x ∧ I.tm P x ∈ P v ∧ (I.Leader P x → ∀ m ∈ l.L, m ∉ l.R → ¬ I.K x ⊂ l.T m) ∧ ¬ I.Reach P s l x v := by
  have hP := U.opt.maximal
  have hreg := hP.toRegular
  have L := S.M.L
  have hc := (hp.facts hreg).1
  have hvA := S.act
  have hmod : I.Modest P C x := by
    by_cases e : T = P v
    · by_contra h
      have h1 : ¬ I.Leader P x := fun h' => h (Or.inl h')
      exact S.main.2 (.base v x S.main.1 (e ▸ K.edge) h1 fun h2 => by by_contra h3; exact h (Or.inr ⟨h2, h3⟩))
    · obtain ⟨e, he, he'⟩ := exists_of_ssubset (hB.ssubset_of_ne (Ne.symm e))
      have h1 : T = insert e (P v) := (eq_of_subset_of_card_le (insert_subset he hB) (by
        rw [card_insert_of_notMem he', hc]; exact I.edge_card _ _ _ (hreg.adm x) K.edge)).symm
      exact Or.inl (K.nocom e ((mem_union.1 (K.sub he)).resolve_left he') h1).2
  have hl5 : I.Leader P x → ∀ m ∈ l.L, m ∉ l.R → ¬ I.K x ⊂ l.T m := fun hl m hm hr hss => by
    obtain ⟨_, k, hk, hkT⟩ := hl.edge_mem T K.edge
    have := K.gift S hreg m (Or.inl hm)
    rw [gift_load hm hr] at this
    exact disjoint_left.1 this hkT (hss.1 hk)
  have ht : I.tm P x ∈ P v := by
    rcases hmod with hl | ⟨hpx, _⟩
    · rw [hl.tm_eq]
      obtain ⟨hb, k, hk, hkT⟩ := hl.edge_mem T K.edge
      by_contra hbv
      have hbJ : I.b x ∈ J P := (mem_union.1 (K.sub_J hb)).resolve_left hbv
      have hk' : k ∈ J P ∨ ∃ o, k ∈ P o ∧ (P o).card ≤ 2 := (mem_union.1 (K.sub_J hkT)).symm.imp id fun h => ⟨v, h, hc.le⟩
      by_cases hr : I.Reach P s l x v
      · obtain ⟨n, P', e, _, R⟩ := L.open hP U.suc hr hvA {I.b x} (singleton_subset_iff.2 hbJ) (fun z T => single_ok _ z T)
          (fun z _ hz => disjoint_of_subset_left (singleton_subset_iff.2 hb) (K.gift S hreg z hz)) (Or.inr ⟨hl, Or.inl rfl⟩)
          (fun _ _ => ⟨fun z _ hz => L.no_K hl.1 (hl5 hl) z hz, k, hk, hk'⟩) (fun z _ _ h => K_not_single h.1 _)
        exact R.no_pair hP U.suc n (by omega) (e ▸ hp)
      · obtain ⟨m, h1, h2, _, h3⟩ := S.M.second U.opt U.com U.num U.suc x hl (fun z hz hz' => hr (hz.trans (S.reach z hz'))) hbJ k hk hk'
        have := K.gift S hreg m (Or.inl h1)
        rw [gift_load h1 h2] at this
        exact h3.elim (disjoint_left.1 this hb) (disjoint_left.1 this hkT)
    · rw [hpx.tm_eq]
      have h1 := ((hpx.facts hreg).2.2.1 T).1 K.edge
      exact (mem_union.1 (K.sub_J (h1 ▸ (hpx.facts hreg).2.2.2.2))).resolve_right (I.own_b P hP x hpx).1
  refine ⟨hmod, ht, hl5, fun hr => ?_⟩
  have htT := hB ht
  obtain ⟨n, P', e, _, R⟩ := L.close hP U.suc hr hvA K.ne {I.tm P x} (singleton_subset_iff.2 (mem_union_left _ ht)) (fun z T _ => single_ok _ z T)
    (fun _ _ => by
      by_contra hcon; push Not at hcon
      have := card_le_card (show P v ⊆ _ from hcon); rw [hc] at this; simp at this)
    (fun z _ hz => disjoint_of_subset_left (singleton_subset_iff.2 htT) (K.gift S hreg z hz))
    (Or.inr (hmod.imp (fun hl => ⟨hl, Or.inl (by rw [hl.tm_eq])⟩) fun h => ⟨⟨Or.inr h.1, h.2⟩, h.1, by rw [h.1.tm_eq], by
      rw [← ((h.1.facts hreg).2.2.1 T).1 K.edge]; exact K.sub_J⟩))
    (fun hl _ => ⟨fun z _ hz => L.no_K hl.1 (hl5 hl) z hz, by
      obtain ⟨_, k, hk, hkT⟩ := hl.edge_mem T K.edge
      exact ⟨k, hk, (mem_union.1 (K.sub_J hkT)).symm.imp id fun h => ⟨v, h, hc.le⟩⟩⟩)
    (fun z _ _ h => K_not_single h.1 _)
  exact R.no_pair hP U.suc n (by omega) (e ▸ hp)

/-- if `v` is loaded and released at once, then nobody holds more or less than before -/
theorem Stage.hold_release (S : I.Stage P C s l H v) : I.Hold P C ((l.add v x T).release v) H := by
  have w : ∀ {m : A}, m ∈ insert v l.L → m ∉ insert v l.R → m ∈ l.L ∧ m ∉ l.R ∧ m ≠ v := fun {m} h h' =>
    have e : m ≠ v := fun e => h' (mem_insert.2 (Or.inl e))
    ⟨(mem_insert.1 h).resolve_left e, fun h'' => h' (mem_insert_of_mem h''), e⟩
  refine ⟨S.hold.sub, S.hold.disj, S.hold.l1, fun i hi => S.hold.out i fun h => hi (mem_insert_of_mem h), fun m hm hr g hg => ?_, fun m hf => ?_,
    fun m hm h hr => ?_⟩
  · obtain ⟨a, b, c⟩ := w hm hr
    simp only [Ld.add, Ld.release, Function.update_of_ne c] at hg; exact S.hold.cov m a b g hg
  · have c : m ≠ v := fun e => S.main.2 (e ▸ hf)
    simp only [Ld.add, Ld.release, Function.update_of_ne c]; exact S.hold.full m hf
  · obtain ⟨a, b, c⟩ := w hm hr
    simp only [Ld.add, Ld.release, Function.update_of_ne c]; exact S.hold.small m a h b

/-- landings stay when `v` is loaded and an agent is released whose exit is not soft -/
theorem Lands.add {a b : A} {m : A} (h : I.Lands P l a b) (hv : v ∉ l.L) (hm : m = v ∨ ¬ I.Soft P (l.ex m)) :
    I.Lands P (l.add v x T) a b ∧ I.Lands P ((l.add v x T).release m) a b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hav : a ≠ v := fun e => hv (e ▸ h1)
  have ham : a ≠ m := fun e => hm.elim (fun h => hav (e.trans h)) fun h => h (by rw [← e, h4]; exact h3)
  have h5 : (l.add v x T).ex a = b := by simp only [Ld.add, Function.update_of_ne hav]; exact h4
  exact ⟨⟨mem_insert_of_mem h1, h2, h3, h5⟩, mem_insert_of_mem h1, fun h => (mem_insert.1 h).elim ham h2, h3, h5⟩

end Core
end EFX.K4
