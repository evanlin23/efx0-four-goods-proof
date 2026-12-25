import Lean4k.Arcs.Placement
/-! # Arcs: runs, the exchanges along walks and cycles -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem ZU.low {I : Core A G} {P : State A G} {z : A} (h : I.ZU P z) : I.LowT P (I.a z) := by
  obtain ⟨_, u, hu, e⟩ := h; exact ⟨u, (I.inU_facts P u hu).2.2.1, e⟩

theorem ZU.frozen {I : Core A G} {P : State A G} {z : A} (h : I.ZU P z) : I.Frozen P z := by
  obtain ⟨i, hi, ha⟩ := h.low
  exact ⟨_, h.1.2, i, ha ▸ I.need_a i _ hi.2⟩

theorem frozen_not_Q (P : State A G) (y : A) (h : I.Frozen P y) : ¬ I.InQ P y := fun hq => I.free_of_card P y (I.inQ_card P y hq).ge h

/-- One gift in an exchange: `y` gives `B` to `x` and uses the goods `D` of `J`. -/
inductive Gift (P : State A G) (s : A → A) (y x : A) (B D : Finset G) : Prop
  /-- a frozen agent gives its base to its successor -/
  | base : I.Frozen P y → x = s y → B = P y → D = ∅ → Gift P s y x B D
  /-- an arc in full -/
  | full : I.InS P y ∨ I.InU P y → I.IsArc P y ⟨x, B, D⟩ → Gift P s y x B D
  /-- an arc to an agent `x = z_t` carried out cheaply: only the good `b_x` is given -/
  | cheap (T D' : Finset G) : I.InS P y ∨ I.InU P y → I.IsArc P y ⟨x, T, D'⟩ → I.ZU P x → I.b x ∉ D' → B = {I.b x} → D = ∅ → Gift P s y x B D
  /-- `x = z_t` gets `K_x`, which lies strictly inside a claim on `e(y)` -/
  | sub (x' : A) (T : Finset G) : I.InS P y ∨ I.InU P y → I.Claim P (I.cend P y) x' T → I.ZU P x → I.K x ⊂ T → B = I.K x → D = I.K x ∩ J P →
      Gift P s y x B D

/-- the two goods of an arc -/
theorem arc_two (P : State A G) (hP : I.Maximal P) (y : A) (hy : I.Host P y) (α : Arc A G) (h : I.IsArc P y α) :
    I.IsEdge α.x (P α.x) α.T ∧ 2 ≤ α.T.card := by
  rcases h.2.2 with h | ⟨g, hg, q, hq, hE, hT, _⟩
  · exact ⟨h.1.2.1, I.two_goods P hP.valid _ (cend_card hP.valid.toIsState hy).1 _ _ h.1.2.1 h.1.2.2.1⟩
  · have hq := (Relation.TransGen.tail'_iff.1 hq).choose_spec.2.1
    refine ⟨hE, I.two_goods P hP.valid q (I.free_of_card P q (I.inQ_card P q hq).ge) _ _ hE ?_⟩
    rcases hT with e | ⟨k, hk, e⟩ <;> rw [e]
    · exact subset_union_left
    · exact insert_subset (mem_union_left _ hk) (singleton_subset_iff.2 (mem_union_right _ hg))

/-- the edge of an arc lies in the zone of its owner together with its cost, and the cost lies in `J` -/
theorem arc_sub (P : State A G) (hP : I.Maximal P) (y : A) (hy : I.Host P y) (α : Arc A G) (h : I.IsArc P y α) :
    α.T ⊆ I.zone P y ∪ α.D ∧ α.D ⊆ J P := by
  obtain ⟨⟨f, hf, _⟩, _⟩ := give_arc hP hy α h; exact ⟨hf.wsub, hf.dJ⟩

/-- the edge of an arc to `z_t` contains `b` and a good of `K` -/
theorem arc_zu (P : State A G) (hP : I.Maximal P) (y : A) (hy : I.Host P y) (α : Arc A G) (h : I.IsArc P y α) (hz : I.Zt P α.x) :
    I.b α.x ∈ α.T ∧ ∃ k ∈ I.K α.x, k ∈ α.T := by
  obtain ⟨hE, h2⟩ := I.arc_two P hP y hy α h
  rw [hz.2] at hE
  obtain ⟨hb, k, hk⟩ := I.edge_mild_a _ _ hz.1 hE h2
  exact ⟨hb, k, (mem_inter.1 hk).2, (mem_inter.1 hk).1⟩

/-- a good in the zone of a host lies in a base with at most two goods -/
theorem zone_small (P : State A G) (y : A) (hy : I.Host P y) (g : G) (hg : g ∈ I.zone P y) : ∃ i, g ∈ P i ∧ (P i).card ≤ 2 := by
  obtain ⟨i, hi, h⟩ := (I.mem_zone P y g).1 hg
  refine ⟨i, h, ?_⟩
  rcases I.desc_root P y i hi with e | hq
  · rw [e]; exact hy.2.1
  · exact (I.inQ_card P i hq).le

section
variable {I} {P : State A G} {s : A → A} {y x : A} {B D : Finset G}

theorem Gift.root (h : I.Gift P s y x B D) (p : A) : ¬ I.Child P p y := by
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  exacts [fun hc => I.frozen_not_Q P y h hc.1, I.not_child P y h p, I.not_child P y h p, I.not_child P y h p]

/-- a frozen agent gives its base to its successor -/
theorem Gift.frozen (h : I.Gift P s y x B D) (hf : I.Frozen P y) : x = s y ∧ B = P y := by
  rcases h with ⟨_, h1, h2, _⟩ | ⟨h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩
  exacts [⟨h1, h2⟩, absurd hf (I.host_of P y h).1, absurd hf (I.host_of P y h).1, absurd hf (I.host_of P y h).1]

/-- every gift can be carried out -/
theorem Gift.give (hP : I.Maximal P) (h : I.Gift P s y x B D) : ∃ f, I.Give P y f B D ∧
    (3 ≤ B.card → I.Host P y ∧ I.Claim P (I.cend P y) x B ∧ (I.cend P y ≠ y → f (I.cend P y) ≠ none)) ∧
    (I.ZU P x → B = I.K x → I.Host P y ∧ (I.cend P y ≠ y → f (I.cend P y) ≠ none)) := by
  rcases h with ⟨⟨g, hg, _⟩, _, rfl, rfl⟩ | ⟨h, ha⟩ | ⟨T, D', h, ha, hz, hb, rfl, rfl⟩ | ⟨x', T, h, hc, hz, hK, rfl, rfl⟩
  · exact ⟨_, I.give_nil P hP y, fun h3 => by rw [hg] at h3; simp at h3, fun hz e => absurd (hg.symm.trans e).symm (I.K_ne_single x hz.1.1.1 g)⟩
  · have h := I.host_of P y h
    obtain ⟨⟨f, h1, h2, _⟩, _⟩ := give_arc hP h _ ha
    refine ⟨f, h1, fun h3 => ?_, fun hz e => ?_⟩
    · have hr : I.RootArc P y x B D := ha.2.2.resolve_right fun ⟨g, _, q, hq, _, hT, _⟩ => by
        have hq := (Relation.TransGen.tail'_iff.1 hq).choose_spec.2.1
        rcases hT with e | ⟨k, _, e⟩
        · have := I.inQ_card P q hq; rw [← e] at this; dsimp only at this; omega
        · have := card_le_two (a := k) (b := g); rw [← e] at this; dsimp only at this; omega
      exact ⟨h, hr.1, h2 hr⟩
    · have := (I.arc_zu P hP y h _ ha hz.1).1
      dsimp only at this
      rw [e, K, mem_insert, mem_singleton] at this
      exact (this.elim (I.ne_bc x) (I.ne_bd x)).elim
  · have h := I.host_of P y h
    obtain ⟨f, h1⟩ := (give_arc hP h _ ha).2 (I.b x) (mem_sdiff.2 ⟨(I.arc_zu P hP y h _ ha hz.1).1, hb⟩)
    exact ⟨f, h1, fun h3 => by simp at h3, fun hz e => absurd e.symm (I.K_ne_single x hz.1.1.1 _)⟩
  · have h := I.host_of P y h
    obtain ⟨f, h1, _, h2⟩ := give_chain hP h
    refine ⟨f, I.give_cost P y f _ _ _ h1 inter_subset_right fun g hg => ?_, fun h3 => ?_, fun _ _ => ⟨h, h2⟩⟩
    · rcases mem_union.1 (hc.2.2.1 (hK.1 hg)) with h' | h'
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_inter.2 ⟨hg, h'⟩)
    · rw [I.K_card x hz.1.1.1] at h3; omega

/-- what the agent `x` gets -/
theorem Gift.gets (hP : I.Maximal P) (hs : I.Succ P s) (h : I.Gift P s y x B D) :
    ¬ I.InQ P x ∧ (I.Hard P x B ∨ (I.Soft P x ∧ B = I.K x) ∨ (I.ZU P x ∧ (B = {I.b x} ∨ B = I.K x))) := by
  have hZ : I.ZU P x → ¬ I.InQ P x := fun hz => I.frozen_not_Q P x hz.frozen
  rcases h with ⟨⟨g, hg, hn⟩, rfl, rfl, rfl⟩ | ⟨h, ha⟩ | ⟨T, D', h, ha, hz, hb, rfl, rfl⟩ | ⟨x', T, h, hc, hz, hK, rfl, rfl⟩
  · have hE := (hs y g hg hn).1
    rw [hg]
    refine ⟨fun hq => ?_, Or.inl ⟨hE, fun h' => I.K_ne_single _ h'.1.1.1 g h'.2.symm⟩⟩
    have := I.E_card P _ hq
    rw [E, ← (I.tab_edge _ _ _ hq).1 hE] at this; simp at this
  · refine ⟨ha.2.1, ?_⟩
    by_cases hS : I.Soft P x ∧ B = I.K x
    · exact Or.inr (Or.inl hS)
    · exact Or.inl ⟨(I.arc_two P hP y (I.host_of P y h) _ ha).1, hS⟩
  · exact ⟨hZ hz, Or.inr (Or.inr ⟨hz, Or.inl rfl⟩)⟩
  · exact ⟨hZ hz, Or.inr (Or.inr ⟨hz, Or.inr rfl⟩)⟩

/-- if `x = z_t` gets only `b_x`, then some good of `K_x` lies in `J` or in a small base -/
theorem Gift.small (hP : I.Maximal P) (hs : I.Succ P s) (h : I.Gift P s y x {I.b x} D) (hz : I.Zt P x) :
    I.ZU P x ∧ ∃ k ∈ I.K x, k ∈ J P ∨ ∃ i, k ∈ P i ∧ (P i).card ≤ 2 := by
  have hE : ¬ I.IsEdge x (P x) {I.b x} := by rw [hz.2]; exact I.no_need_a x _
  rcases id h with ⟨⟨g, hg, hn⟩, rfl, h2, _⟩ | ⟨h, ha⟩ | ⟨T, D', h, ha, hz, hb, _, _⟩ | ⟨x', T, h, hc, hz, hK, e, _⟩
  · have := (hs y g hg hn).1; rw [← hg, ← h2] at this; exact absurd this hE
  · exact absurd (I.arc_two P hP y (I.host_of P y h) _ ha).1 hE
  · obtain ⟨_, k, hk, hkT⟩ := I.arc_zu P hP y (I.host_of P y h) _ ha hz.1
    refine ⟨hz, k, hk, ?_⟩
    have hsub := I.arc_sub P hP y (I.host_of P y h) _ ha
    rcases mem_union.1 (hsub.1 hkT) with h' | h'
    · exact Or.inr (I.zone_small P y (I.host_of P y h) k h')
    · exact Or.inl (hsub.2 h')
  · exact absurd e.symm (I.K_ne_single x hz.1.1.1 _)
end

/-- A **run**: every `y ∈ W` gives `B y` to `x y` and uses the goods `D y` of `J`. If `z₀ = some z`, then `z` starts the run with the goods `B₀`
from `J`. A target of a gift that is not in `W` puts its base into `J`. -/
structure Run (P : State A G) (s : A → A) (W : Finset A) (x : A → A) (B D : A → Finset G) (z₀ : Option A) (B₀ : Finset G) : Prop where
  gift : ∀ y ∈ W, I.Gift P s y (x y) (B y) (D y)
  inj : ∀ y ∈ W, ∀ y' ∈ W, x y = x y' → y = y'
  cost : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' → Disjoint (D y) (D y')
  back : ∀ y ∈ W, z₀ = some y ∨ ∃ y' ∈ W, x y' = y
  frz : ∀ y ∈ W, I.Frozen P (x y) → x y ∈ W
  start : ∀ z, z₀ = some z → z ∈ W ∧ (∀ y ∈ W, x y ≠ z) ∧ B₀ ⊆ J P ∧ (∀ y ∈ W, Disjoint B₀ (D y)) ∧
    ((I.Soft P z ∧ B₀ = I.K z) ∨ (I.ZU P z ∧ B₀ = {I.b z} ∧ ∃ k ∈ I.K z, k ∈ J P ∨ ∃ i, k ∈ P i ∧ (P i).card ≤ 2))
  noK : ∀ f, I.ZU P f → ((z₀ = some f ∧ B₀ = {I.b f}) ∨ ∃ y ∈ W, x y = f ∧ B y = {I.b f}) → ∀ y ∈ W, ¬ I.K f ⊂ B y

section
variable {I} {P : State A G} {s : A → A} {W : Finset A} {x : A → A} {B D : A → Finset G} {z₀ : Option A} {B₀ : Finset G}
  (hP : I.Maximal P) (hs : I.Succ P s) (R : I.Run P s W x B D z₀ B₀)
include hP hs R

/-- **the run lemma**. A run is an exchange, and Σ stays the same. No agent of `Q` moves. An agent that moves is in `U` and gets its top or
its `K`, or it is some `z_t` with `U_t ≠ ∅` and gets `{b}` or `K`. -/
theorem Run.main : ∃ P' : State A G, I.Exchange P P' ∧ (∀ y ∈ W, P' (x y) = B y) ∧ (∀ z, z₀ = some z → P' z = B₀) ∧
    (∀ m, P' m ≠ P m → (∃ y ∈ W, x y = m) ∨ z₀ = some m) ∧
    (∀ m, ((∃ y ∈ W, x y = m) ∨ z₀ = some m) → P' m ≠ P m ∧
      ((I.InU P m ∧ (P' m = {I.a m} ∨ P' m = I.K m)) ∨ (I.ZU P m ∧ (P' m = {I.b m} ∨ P' m = I.K m)))) ∧
    ∀ y ∈ W, I.ZU P (x y) → B y = I.K (x y) → I.cend P y = y := by
  classical
  have st := hP.valid.toIsState
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P st h h'
  have hf : ∀ y, ∃ f, y ∈ W → I.Give P y f (B y) (D y) ∧
      (3 ≤ (B y).card → I.Host P y ∧ I.Claim P (I.cend P y) (x y) (B y) ∧ (I.cend P y ≠ y → f (I.cend P y) ≠ none)) ∧
      (I.ZU P (x y) → B y = I.K (x y) → I.Host P y ∧ (I.cend P y ≠ y → f (I.cend P y) ≠ none)) := fun y => by
    by_cases hy : y ∈ W
    · obtain ⟨f, hf⟩ := (R.gift y hy).give hP; exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => none, fun h => absurd h hy⟩
  choose f hf using hf
  have fQ : ∀ y ∈ W, ∀ m C, f y m = some C → I.InQ P m ∧ I.Adm m C ∧ I.phi m (P m) ≤ I.phi m C ∧ C.card = 2 := by
    intro y hy m C hm
    obtain ⟨h1, h2, h3⟩ := (hf y hy).1.dom m C hm
    have hq := (I.desc_root P y m h1).resolve_left h2
    refine ⟨hq, ?_⟩
    rcases h3 with rfl | ⟨k, hk, rfl⟩
    · have hE := (I.tab_edge m _ _ hq).2 rfl
      exact ⟨I.edge_adm m _ _ (hP.adm m) hE, (I.P2 m _ _ (hP.adm m) hE fun h => by
        have := I.inQ_card P m hq; rw [h.2.1] at this; simp at this).le, I.E_card P m hq⟩
    · have := I.pair_adm m _ hq k hk
      exact ⟨this.1, this.2.1, card_pair fun e => (mem_sdiff.1 (I.tq_mem P m hq)).2 (by rw [e]; exact hk)⟩
  -- what a receiver gets
  let Recv : A → Finset G → Prop := fun m C => (∃ y ∈ W, x y = m ∧ C = B y) ∨ (z₀ = some m ∧ C = B₀)
  have gets : ∀ m C, Recv m C → ¬ I.InQ P m ∧ (I.Hard P m C ∨ (I.Soft P m ∧ C = I.K m) ∨ (I.ZU P m ∧ (C = {I.b m} ∨ C = I.K m))) := by
    rintro m C (⟨y, hy, rfl, rfl⟩ | ⟨h, rfl⟩)
    · exact (R.gift y hy).gets hP hs
    · rcases (R.start m h).2.2.2.2 with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
      · exact ⟨I.inU_not_Q P m (Or.inl h1), Or.inr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨I.frozen_not_Q P m h1.frozen, Or.inr (Or.inr ⟨h1, Or.inl h2⟩)⟩
  let N : Option A → A → Finset G → Prop := fun i m C => match i with
    | none => z₀ = some m ∧ C = B₀
    | some y => y ∈ W ∧ ((x y = m ∧ C = B y) ∨ f y m = some C)
  have hN : ∀ i m C, N i m C → Recv m C ∨ ∃ y ∈ W, f y m = some C := by
    rintro (_ | y) m C hh
    · exact Or.inl (Or.inr hh)
    · rcases hh with ⟨hy, ⟨h1, h2⟩ | hh⟩
      · exact Or.inl (Or.inl ⟨y, hy, h1, h2⟩)
      · exact Or.inr ⟨y, hy, hh⟩
  have hJz : ∀ y y', y' ∈ W → Disjoint (I.zone P y) (D y') := fun y y' hy' =>
    disjoint_of_subset_right (hf y' hy').1.dJ (I.zone_disj_J P y)
  obtain ⟨P', hst, e1, e2⟩ := I.apply_moves P st N (fun i => match i with | none => if z₀ = none then ∅ else B₀ | some y => I.zone P y ∪ D y)
    (by
      intro i m C hh
      rcases hN i m C hh with hh | ⟨y, hy, hh⟩
      · rcases (gets m C hh).2 with h | ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩
        exacts [I.edge_sub m h.1, I.sub2 _ (I.cR _) (I.dR _), I.sub1 _ (I.bR _), I.sub2 _ (I.cR _) (I.dR _)]
      · exact I.adm_sub m (fQ y hy m C hh).2.1)
    (by
      rintro (_ | y) m C hh
      · obtain ⟨h1, rfl⟩ := hh
        show C ⊆ if z₀ = none then ∅ else C
        rw [if_neg (by rw [h1]; simp)]
      · rcases hh with ⟨hy, ⟨rfl, rfl⟩ | hh⟩
        exacts [(hf y hy).1.wsub, (hf y hy).1.sub m C hh])
    (by
      have key : ∀ m, z₀ = some m → ∀ y ∈ W, Disjoint B₀ (I.zone P y ∪ D y) := fun m hm y hy => by
        obtain ⟨_, _, h3, h4, _⟩ := R.start m hm
        rw [disjoint_union_right]
        exact ⟨(disjoint_of_subset_right h3 (I.zone_disj_J P y)).symm, h4 y hy⟩
      rintro (_ | y) (_ | y') m m' C C' hh hh' hne
      · exact absurd rfl hne
      · show Disjoint (if z₀ = none then ∅ else B₀) _
        rw [if_neg (by rw [hh.1]; simp)]; exact key m hh.1 y' hh'.1
      · show Disjoint _ (if z₀ = none then ∅ else B₀)
        rw [if_neg (by rw [hh'.1]; simp)]; exact (key m' hh'.1 y hh.1).symm
      · have hne : y ≠ y' := fun e => hne (e ▸ rfl)
        show Disjoint (I.zone P y ∪ D y) (I.zone P y' ∪ D y')
        rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
        exact ⟨⟨I.zone_disj P hP y y' (R.gift y hh.1).root (R.gift y' hh'.1).root hne, hJz y y' hh'.1⟩, (hJz y' y hh.1).symm,
          R.cost y hh.1 y' hh'.1 hne⟩)
    (by
      rintro (_ | y) m m' C C' hh hh' hne
      · exact absurd (Option.some.inj (hh.1.symm.trans hh'.1)) hne
      · rcases hh with ⟨hy, ⟨h1, rfl⟩ | hh⟩ <;> rcases hh' with ⟨_, ⟨h2, rfl⟩ | hh'⟩
        · exact absurd (h1.symm.trans h2) hne
        · exact ((hf y hy).1.wdisj m' C' hh').symm
        · exact (hf y hy).1.wdisj m C hh
        · exact (hf y hy).1.disj m m' C C' hne hh hh')
    (by
      have rq : ∀ m C, Recv m C → ∀ y ∈ W, ∀ C', f y m ≠ some C' := fun m C hr y hy C' hf' => (gets m C hr).1 (fQ y hy m C' hf').1
      rintro (_ | y) (_ | y') m C C' hh hh'
      · rw [hh.2, hh'.2]
      · rcases hh' with ⟨hy', ⟨h1, _⟩ | hh'⟩
        · exact absurd h1 ((R.start m hh.1).2.1 y' hy')
        · exact absurd hh' (rq m C (Or.inr hh) y' hy' C')
      · rcases hh with ⟨hy, ⟨h1, _⟩ | hh⟩
        · exact absurd h1 ((R.start m hh'.1).2.1 y hy)
        · exact absurd hh (rq m C' (Or.inr hh') y hy C)
      · rcases hh with ⟨hy, ⟨h1, h2⟩ | hh⟩ <;> rcases hh' with ⟨hy', ⟨h3, h4⟩ | hh'⟩
        · rw [h2, h4, R.inj y hy y' hy' (h1.trans h3.symm)]
        · exact absurd hh' (rq m C (Or.inl ⟨y, hy, h1, h2⟩) y' hy' C')
        · exact absurd hh (rq m C' (Or.inl ⟨y', hy', h3, h4⟩) y hy C)
        · have := I.root_unique P hP y y' m ((hf y hy).1.dom m C hh).1 ((hf y' hy').1.dom m C' hh').1 (R.gift y hy).root (R.gift y' hy').root
          subst this; exact Option.some.inj (hh.symm.trans hh'))
    (by
      rintro (_ | y) m C g z hh hg hz
      · rw [hh.2] at hg; exact absurd hz ((mem_J P g).1 ((R.start m hh.1).2.2.1 hg) z)
      · have hy := hh.1
        by_cases hzy : z = y
        · subst hzy
          rcases R.back z hy with h1 | ⟨y', hy', e⟩
          · exact ⟨none, _, h1, rfl⟩
          · exact ⟨some y', _, hy', Or.inl ⟨e, rfl⟩⟩
        · cases hfz : f y z with
          | some C' => exact ⟨some y, C', hy, Or.inr hfz⟩
          | none =>
            exfalso
            have := (hf y hy).1.fresh z g hz hzy hfz
            rcases hh.2 with ⟨_, rfl⟩ | hh
            · exact this.1 hg
            · exact this.2 m C hh hg)
  have r1 : ∀ m C, Recv m C → P' m = C := by
    rintro m C (⟨y, hy, h1, h2⟩ | hr)
    · exact e1 (some y) m C ⟨hy, Or.inl ⟨h1, h2⟩⟩
    · exact e1 none m C hr
  have r2 : ∀ y ∈ W, ∀ m C, f y m = some C → P' m = C := fun y hy m C hf' => e1 (some y) m C ⟨hy, Or.inr hf'⟩
  have cs : ∀ m, P' m ≠ P m → Recv m (P' m) ∨ ∃ y ∈ W, f y m = some (P' m) := by
    intro m hne
    by_contra hc
    push Not at hc
    refine hne (e2 m fun i C hh => ?_)
    rcases hN i m C hh with hh | ⟨y, hy, hh⟩
    · exact hc.1 ((r1 m C hh).symm ▸ hh)
    · exact hc.2 y hy (by rw [r2 y hy m C hh]; exact hh)
  have ne : ∀ m C, Recv m C → C ≠ P m := by
    intro m C hr
    rcases (gets m C hr).2 with h | ⟨h, rfl⟩ | ⟨h, rfl | rfl⟩
    · rintro rfl
      obtain ⟨g, hg⟩ := I.edge_nonempty _ _ _ h.1
      exact disjoint_left.1 (I.edge_disj _ h.1) hg hg
    · rw [h.2.2]; exact I.K_ne_single _ h.1.1 _
    · rw [h.1.2]; exact fun e => I.ne_ab m (singleton_injective e).symm
    · rw [h.1.2]; exact I.K_ne_single _ h.1.1.1 _
  have wmv : ∀ y ∈ W, P' y ≠ P y := fun y hy => by
    rcases R.back y hy with h1 | ⟨y', hy', e⟩
    · rw [r1 y _ (Or.inr ⟨h1, rfl⟩)]; exact ne y _ (Or.inr ⟨h1, rfl⟩)
    · rw [r1 y _ (Or.inl ⟨y', hy', e, rfl⟩)]; exact ne y _ (Or.inl ⟨y', hy', e, rfl⟩)
  have frW : ∀ y, I.Frozen P y → P' y ≠ P y → y ∈ W := fun y hfr hne => by
    rcases cs y hne with (⟨y', hy', e, _⟩ | ⟨h, _⟩) | ⟨y', hy', hf'⟩
    · exact e ▸ R.frz y' hy' (e.symm ▸ hfr)
    · exact (R.start y h).1
    · exact absurd (fQ y' hy' y _ hf').1 (I.frozen_not_Q P y hfr)
  have pass : ∀ y g, P y = {g} → I.Needed P g → P' y ≠ P y → P' (s y) = {g} := fun y g hg hn hne => by
    have hy := frW y ⟨g, hg, hn⟩ hne
    obtain ⟨h1, h2⟩ := (R.gift y hy).frozen ⟨g, hg, hn⟩
    rw [← h1, r1 _ _ (Or.inl ⟨y, hy, rfl, rfl⟩), h2, hg]
  -- an agent that falls gets `{b}` or `K`, and `U_t ≠ ∅`
  have fall : ∀ z, I.Falls P P' z → I.ZU P z ∧ Recv z (P' z) := fun z hz => by
    rcases cs z hz.moves with hr | ⟨y, hy, hf'⟩
    · refine ⟨?_, hr⟩
      rcases (gets z _ hr).2 with h | ⟨h, _⟩ | ⟨h, _⟩
      · exfalso
        have hE := h.1
        rw [hz.1.2] at hE
        rcases hz.2.2 with e | e <;> rw [e] at hE
        · exact I.no_need_a z _ hE
        · have := (I.edge_mild_a z _ hz.1.1 hE (I.K_card z hz.1.1.1).ge).1
          rw [K, mem_insert, mem_singleton] at this
          exact this.elim (I.ne_bc z) (I.ne_bd z)
      · exact absurd (hz.1.2.symm.trans h.2.2) fun e => I.ne_ab z (singleton_injective e)
      · exact h
    · exact absurd (fQ y hy z _ hf').1 (I.frozen_not_Q P z hz.frozen)
  have hX : I.Exchange P P' := by
    refine ⟨hst, fun y g hg hn hne => ⟨s y, pass y g hg hn hne, (hs y g hg hn).2.1⟩, fun m hne => ?_, fun m hne h3 => ?_, fun m hz e i hss => ?_⟩
    · rcases cs m hne with hr | ⟨y, hy, hf'⟩
      · rcases (gets m _ hr).2 with h | ⟨h, e⟩ | ⟨h, e⟩
        · refine Or.inr ⟨I.edge_adm m _ _ (hP.adm m) h.1, ?_, fun hl => ?_⟩
          · by_cases hk : I.KEdge m (P m) (P' m)
            · exact (I.P2K m _ _ hk).ge
            · exact (I.P2 m _ _ (hP.adm m) h.1 hk).le
          · have hE := h.1
            rw [hl.2, hl.1.2] at hE
            exact I.ne_ab m (singleton_injective ((I.edge_lazy m hl.1.1 _).1 hE)).symm
        · have hm := I.phi_mild m h.1
          rw [e, h.2.2]
          exact Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, rfl⟩)))), by rw [hm.2.1, hm.2.2], fun h' => I.K_ne_single m h.1.1 _ h'.2⟩
        · exact Or.inl ⟨h.1, h.low, e⟩
      · have h := fQ y hy m _ hf'
        exact Or.inr ⟨h.2.1, h.2.2.1, fun hl => I.lazy_not_Q P m hl.1 h.1⟩
    · rcases cs m hne with (⟨y, hy, e, e'⟩ | ⟨h, e⟩) | ⟨y, hy, hf'⟩
      · obtain ⟨h1, h2, h4⟩ := (hf y hy).2.1 (e' ▸ h3)
        refine hP.claim I P' m _ (x y) (e'.symm ▸ h2) (cend_card st h1).1 ?_
        by_cases ec : I.cend P y = y
        · rw [ec]; exact wmv y hy
        · obtain ⟨C, hC⟩ := Option.ne_none_iff_exists'.1 (h4 ec)
          have h := fQ y hy _ _ hC
          rw [r2 y hy _ _ hC]
          rintro rfl
          have hE := (((hf y hy).1.dom _ _ hC).2.2)
          have ht := I.tq_mem P _ h.1
          rcases hE with e | ⟨k, _, e⟩
          · exact (mem_sdiff.1 ht).2 (by rw [e]; exact ht)
          · exact (mem_sdiff.1 ht).2 (by rw [e]; exact mem_insert_self _ _)
      · rcases (R.start m h).2.2.2.2 with ⟨_, h2⟩ | ⟨_, h2, _⟩ <;> rw [e, h2] at h3
        · have := card_le_two (a := I.c m) (b := I.d m); rw [K] at h3; omega
        · simp at h3
      · have := (fQ y hy m _ hf').2.2.2; omega
    · obtain ⟨hzu, hr⟩ := fall m hz
      have hKc := I.K_card m hz.1.1.1
      have h3 := card_lt_card hss
      by_cases hi : P' i = P i
      · -- an old base
        have hk : ∃ k ∈ I.K m, k ∈ J P ∨ ∃ i, k ∈ P i ∧ (P i).card ≤ 2 := by
          rcases hr with ⟨y, hy, rfl, e'⟩ | ⟨h, e'⟩
          · have := R.gift y hy; rw [← e', e] at this; exact (this.small hP hs hz.1).2
          · rcases (R.start m h).2.2.2.2 with ⟨h1, _⟩ | ⟨_, _, h1⟩
            · exact absurd (hz.1.2.symm.trans h1.2.2) fun e => I.ne_ab m (singleton_injective e)
            · exact h1
        obtain ⟨k, hk, hk'⟩ := hk
        have hki : k ∈ P i := hi ▸ hss.1 hk
        rcases hk' with h | ⟨j, h, hc⟩
        · exact (mem_J P k).1 h i hki
        · rw [uh h hki, ← hi] at hc; omega
      · rcases cs i hi with (⟨y, hy, _, e'⟩ | ⟨h, e'⟩) | ⟨y, hy, hf'⟩
        · refine R.noK m hzu ?_ y hy (e' ▸ hss)
          rcases hr with ⟨y, hy, h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inr ⟨y, hy, h1, h2.symm.trans e⟩
          · exact Or.inl ⟨h1, h2.symm.trans e⟩
        · rw [e'] at h3
          rcases (R.start i h).2.2.2.2 with ⟨h1, h2⟩ | ⟨_, h2, _⟩ <;> rw [h2] at h3
          · have := I.K_card i h1.1.1; omega
          · rw [card_singleton] at h3; omega
        · have := (fQ y hy i _ hf').2.2.2; omega
  -- whoever rises gets the good of an agent that falls, and is in `U`
  have rise : ∀ m, I.phi m (P m) < I.phi m (P' m) → I.InU P m ∧ P' m = {I.a m} := by
    intro m hm
    by_contra hc
    refine hP.no_exchange I hX m hm fun z hz e => hc ?_
    have hzu := (fall z hz).1
    have hn := hzu.frozen
    obtain ⟨g, hg, hn⟩ := hn
    obtain rfl : g = I.a z := singleton_injective (hg.symm.trans hz.1.2)
    have h1 := pass z _ hg hn hz.moves
    have h2 := (hs z _ hg hn).2.2 hzu.2
    have : m = s z := I.unique_holder P' hst (g := I.a z) (by rw [e]; exact mem_singleton_self _) (by rw [h1]; exact mem_singleton_self _)
    rw [this]; exact ⟨h2.1, by rw [h1, h2.2]⟩
  have noQ : ∀ y ∈ W, ∀ m, f y m = none := by
    intro y hy m
    by_contra hne
    obtain ⟨c, C, h1, h2⟩ := (hf y hy).1.rise ⟨m, hne⟩
    have := rise c (by rw [r2 y hy c C h1]; exact h2)
    exact I.inU_not_Q P c this.1 (fQ y hy c C h1).1
  refine ⟨P', hX, fun y hy => r1 _ _ (Or.inl ⟨y, hy, rfl, rfl⟩), fun z hz => r1 _ _ (Or.inr ⟨hz, rfl⟩), fun m hne => ?_, fun m hm => ?_,
    fun y hy hz e => ?_⟩
  · rcases cs m hne with (⟨y, hy, e, _⟩ | ⟨h, _⟩) | ⟨y, hy, hf'⟩
    · exact Or.inl ⟨y, hy, e⟩
    · exact Or.inr h
    · rw [noQ y hy m] at hf'; cases hf'
  · have hr : Recv m (P' m) := by
      rcases hm with ⟨y, hy, e⟩ | h
      · have : Recv m (B y) := Or.inl ⟨y, hy, e, rfl⟩
        rw [r1 m _ this]; exact this
      · have : Recv m B₀ := Or.inr ⟨h, rfl⟩
        rw [r1 m _ this]; exact this
    have hne := ne m _ hr
    refine ⟨hne, ?_⟩
    rcases (gets m _ hr).2 with h | ⟨h, e⟩ | h
    · by_cases hk : I.KEdge m (P m) (P' m)
      · -- a frozen agent at `{b}` that gets `K`: its successor rises
        exfalso
        have hfr : I.Frozen P m := by by_contra h'; exact h.2 ⟨⟨hk.1, h', hk.2.1⟩, hk.2.2⟩
        obtain ⟨g, hg, hn⟩ := hfr
        obtain rfl : g = I.b m := singleton_injective (hg.symm.trans hk.2.1)
        have h1 := pass m _ hg hn hne
        have hE := (hs m _ hg hn).1
        have h2 := rise (s m) (by
          rw [h1]; exact I.P2 _ _ _ (hP.adm _) hE fun hk' => I.K_ne_single _ hk'.1.1 _ hk'.2.2.symm)
        have h3 := (I.inU_facts P _ h2.1).2.2.1
        obtain ⟨z, hz, hza⟩ := hP.top _ h3
        have hab : I.b m = I.a (s m) := singleton_injective (h1.symm.trans h2.2)
        have : z = m := uh (g := I.b m) (by rw [hz.2, hza, hab]; exact mem_singleton_self _) (by rw [hg]; exact mem_singleton_self _)
        subst this
        exact I.ne_ab z (hza.trans hab.symm)
      · have := rise m (I.P2 m _ _ (hP.adm m) h.1 hk)
        exact Or.inl ⟨this.1, Or.inl this.2⟩
    · exact Or.inl ⟨Or.inl h, Or.inr e⟩
    · exact Or.inr h
  · by_contra hc
    exact ((hf y hy).2.2 hz e).2 hc (noQ y hy _)

/-- a run in which an arc with a hard edge is carried out in full is impossible -/
theorem Run.no_hard (y : A) (hy : y ∈ W) (hh : I.Hard P (x y) (B y)) (h2 : 2 ≤ (B y).card) : False := by
  obtain ⟨P', _, h1, _, _, h3, _⟩ := R.main hP hs
  have h4 := (h3 (x y) (Or.inl ⟨y, hy, rfl⟩)).2
  rw [h1 y hy] at h4
  rcases h4 with ⟨hU, _⟩ | ⟨hz, h | h⟩
  · exact I.hard_not_U P _ _ hh h2 hU
  · rw [h] at h2; simp at h2
  · have hE := hh.1
    rw [hz.1.2, h] at hE
    have := (I.edge_mild_a _ _ hz.1.1 hE (I.K_card _ hz.1.1.1).ge).1
    rw [K, mem_insert, mem_singleton] at this
    exact this.elim (I.ne_bc _) (I.ne_bd _)

end

end Core
end EFX.K4
