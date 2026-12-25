import Lean4k.Loading.Load
/-! # Loading: held goods, commits, and loading `S` and the soft agents -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the goods of `J` are held by agents in such a way that no agent holds an edge of another agent strictly; the costs of the agents that are not
released are held, an agent of `S` and a soft agent only hold their own cost, and nothing is held in the zone of an agent of `S ∪ U` that is not
loaded -/
structure Hold (P : State A G) (σ : A → Option (Arc A G)) (R : Finset A) (hb : A → Finset G) : Prop where
  sub : ∀ i, hb i ⊆ J P
  disj : ∀ i j, i ≠ j → Disjoint (hb i) (hb j)
  ok : ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P i ∪ hb i
  cov : ∀ m α, σ m = some α → m ∉ R → ∀ g ∈ α.D, ∃ i, g ∈ hb i
  zone : ∀ m, I.InS P m ∨ I.InU P m → σ m = none → ∀ i, I.Desc P m i → hb i = ∅
  own : ∀ m α, σ m = some α → m ∉ R → I.InS P m ∨ I.Soft P m → hb m ⊆ α.D

/-- the pile: the goods of `J` that nobody holds -/
noncomputable def pile (P : State A G) (hb : A → Finset G) : Finset G := (J P).filter fun g => ∀ i, g ∉ hb i

theorem mem_pile (P : State A G) (hb : A → Finset G) (g : G) : g ∈ pile P hb ↔ g ∈ J P ∧ ∀ i, g ∉ hb i := by simp [pile]

/-- the commits are loaded with the arcs `T_x` and are not released -/
def Coms (P : State A G) (C : A → Option A) (σ : A → Option (Arc A G)) (R : Finset A) : Prop :=
  ∀ u x, C u = some x → σ u = some ⟨x, I.T3 x, I.cst P u x⟩ ∧ u ∉ R

/-- if all goods of `J` are held in this way, then there is a valid split -/
theorem split_of (P : State A G) (hP : I.IsState P) (hb : A → Finset G) (h1 : ∀ i j, i ≠ j → Disjoint (hb i) (hb j)) (h0 : ∀ i, hb i ⊆ J P)
    (h2 : ∀ g ∈ J P, ∃ i, g ∈ hb i) (h3 : ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P i ∪ hb i) : I.HasSplit P := by
  have hx : ∀ g, ∃ i, g ∈ P i ∪ hb i := fun g => by
    by_cases h : g ∈ J P
    · obtain ⟨i, hi⟩ := h2 g h; exact ⟨i, mem_union_right _ hi⟩
    · rw [mem_J] at h; push Not at h; obtain ⟨i, hi⟩ := h; exact ⟨i, mem_union_left _ hi⟩
  choose X hX using hx
  have key : ∀ i g, g ∈ P i ∪ hb i → X g = i := by
    intro i g hg
    by_contra hne
    rcases mem_union.1 hg with h | h <;> rcases mem_union.1 (hX g) with h' | h'
    · exact disjoint_left.1 (hP.disj _ _ hne) h' h
    · exact (mem_J P g).1 (h0 _ h') i h
    · exact (mem_J P g).1 (h0 _ h) _ h'
    · exact disjoint_left.1 (h1 _ _ hne) h' h
  refine ⟨X, fun i g hg => key i g (mem_union_left _ hg), fun i j T hij hE hss => h3 i j T hij hE ?_⟩
  have : (univ.filter fun g => X g = i) = P i ∪ hb i := by
    ext g; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h ▸ hX g, key i g⟩
  rwa [← this]

theorem soft_edge (P : State A G) (j : A) (h : I.Soft P j) : I.IsEdge j (P j) (I.K j) := by
  rw [h.2.2, I.edge_b j h.1.1]; exact Or.inr ⟨rfl, h.1.2.1⟩

section
variable {I} {P : State A G} {C : A → Option A} {s : A → A} {σ : A → Option (Arc A G)} {R : Finset A} {hb : A → Finset G}

theorem Hold.pile_cost (H : I.Hold P σ R hb) (S : Finset G) (hS : S ⊆ pile P hb) (m : A) (α : Arc A G) (h : m ∉ R) (e : σ m = some α) :
    Disjoint S α.D := disjoint_left.2 fun g hg hD => by
  obtain ⟨i, hi⟩ := H.cov m α e h g hD
  exact ((mem_pile ..).1 (hS hg)).2 i hi

/-- **an arc for every agent that is not loaded**: if there is no valid split, then an agent of `S ∪ U` that is not loaded has an arc whose cost lies
in the pile and whose exit is not a soft agent that is not loaded -/
theorem Hold.exists_arc (H : I.Hold P σ R hb) (hP : I.Maximal P) (hns : ¬ I.HasSplit P) (m : A) (hm : I.InS P m ∨ I.InU P m) (h0 : σ m = none)
    (N : Finset A) (hN : ∀ j ∈ N, I.Soft P j ∧ j ≠ m ∧ σ j = none) :
    ∃ α, I.IsArc P m α ∧ α.D ⊆ pile P hb ∧ ¬ (α.x ∈ N ∧ α.T ≠ P (I.cend P m)) := by
  by_contra hc
  push Not at hc
  obtain ⟨hb', h1, h2, h3, h4, h5⟩ := placement hP (I.host_of P m hm) (pile P hb) (filter_subset _ _) N (fun j hj => ⟨(hN j hj).1, (hN j hj).2.1⟩) hc
  have h6 : ∀ i, hb' i ≠ ∅ → hb i = ∅ := fun i hi => (h4 i hi).elim (H.zone m hm h0 i) fun hj =>
    H.zone i (Or.inr (Or.inl (hN i hj).1)) (hN i hj).2.2 i .refl
  have h7 : ∀ i j, Disjoint (hb i) (hb' j) := fun i j => disjoint_left.2 fun g hg hg' => ((mem_pile ..).1 (h1 j hg')).2 i hg
  refine hns (I.split_of P hP.valid.toIsState (fun i => hb i ∪ hb' i) (fun i j hij => ?_) (fun i => union_subset (H.sub i) ((h1 i).trans (filter_subset _ _)))
    (fun g hg => ?_) fun i j T hij hE => ?_)
  · rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨H.disj i j hij, h7 i j⟩, (h7 j i).symm, h2 i j hij⟩
  · by_cases h : ∃ i, g ∈ hb i
    · obtain ⟨i, hi⟩ := h; exact ⟨i, mem_union_left _ hi⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h3 g ((mem_pile ..).2 ⟨hg, h⟩); exact ⟨i, mem_union_right _ hi⟩
  · by_cases e : hb' i = ∅
    · simp only [e, union_empty]; exact H.ok i j T hij hE
    · simp only [h6 i e, empty_union]; exact h5 i j T hij hE

/-- the edge of an arc with its cost in the pile meets the zone of its owner -/
theorem Load.meets (L : I.Load P σ R) (ac : I.Acyc P s σ) (H : I.Hold P σ R hb) (com : I.Coms P C σ R) (hO : I.Optimal P C) (hs : I.Succ P s) (v : A)
    (hv : I.InS P v ∨ I.InU P v) (α : Arc A G) (ha : I.IsArc P v α) (hD : α.D ⊆ pile P hb) (hl : I.Soft P α.x → σ α.x ≠ none) :
    ∃ g ∈ α.T, g ∈ I.zone P v := by
  have hP := hO.maximal
  have hh := I.host_of P v hv
  have hde := I.desc_cend P hP.valid.toIsState v hh
  rcases id ha.2.2 with ⟨hc, e⟩ | ⟨g, hg, q, hq, _, hT, _⟩
  · by_contra hno
    push Not at hno
    have hTJ : α.T ⊆ J P := fun g hg => (mem_union.1 (hc.2.2.1 hg)).resolve_left fun h => hno g hg (I.sub_zone P v _ hde h)
    have hTD : α.T = α.D := by rw [e, inter_eq_left.2 hTJ]
    have hdis := fun m β h e => H.pile_cost α.T (hTD ▸ hD) m β h e
    by_cases hS : I.Soft P α.x ∧ α.T = I.K α.x
    · exact L.self ac hP hs α.x hS.1 (hl hS.1) (hS.2 ▸ hTJ) (hS.2 ▸ hdis)
    · obtain ⟨j, hj, hK⟩ := I.hard_in_J P hP α.x α.T ⟨hc.2.1, hS⟩ hTJ
      have hje : j = I.cend P v := by
        by_contra hne; exact hc.2.2.2 j _ hne (I.soft_edge P j hj) hK
      have hjv : j = v := (cend_eq_or hP.valid.toIsState hh).elim (fun e => hje.trans e) fun h => absurd (hje ▸ h) (I.inU_not_Q P j (Or.inl hj))
      rw [← hje] at hc
      exact I.soft_claim P C hO j α.x hj α.T hc hTJ hK fun u y hu => (hdis u _ (com u y hu).2 (com u y hu).1).symm
  · have hqd := (gpath_desc hP hh g hg _ _ hq).to_reflTransGen
    have hz := I.sub_zone P v q (hde.trans hqd)
    rcases hT with e | ⟨h, h1, e⟩
    · obtain ⟨g', hg'⟩ : (P q).Nonempty := card_pos.1 (by
        have := (Relation.TransGen.tail'_iff.1 hq).choose_spec.2.1; have := I.inQ_card P q this; omega)
      exact ⟨g', by rw [e]; exact hg', hz hg'⟩
    · exact ⟨h, by rw [e]; exact mem_insert_self _ _, hz h1⟩

/-- an agent with at most one good can hold the cost of its arc -/
theorem small_holds (hP : I.Maximal P) (v : A) (hv : I.InS P v ∨ I.Soft P v) (α : Arc A G) (ha : I.IsArc P v α) (hm : ∃ g ∈ α.T, g ∈ I.zone P v)
    (j : A) (T : Finset G) (hj : v ≠ j) (hE : I.IsEdge j (P j) T) : ¬ T ⊂ P v ∪ α.D := by
  have hh := I.host_of P v (hv.imp id Or.inl)
  have hc : (P v).card ≤ 1 := hv.elim (·.2.2.1) fun h => by rw [h.2.2]; simp
  rcases ha.2.2 with ⟨hcl, e⟩ | ⟨g, hg, _, _, _, _, e⟩
  · rw [cend_one hP.valid.toIsState hh hc] at hcl
    obtain ⟨g, hg, hz⟩ := hm
    have hgv : g ∈ P v := (mem_union.1 (hcl.2.2.1 hg)).resolve_right fun h => disjoint_left.1 (I.zone_disj_J P v) hz h
    have : P v ∪ α.D = α.T := by
      rw [e]
      have h1 : P v ⊆ α.T := fun g' hg' => card_le_one.1 hc g hgv g' hg' ▸ hg
      ext x
      simp only [mem_union, mem_inter]
      exact ⟨fun h => h.elim (fun h => h1 h) (·.1), fun h => (mem_union.1 (hcl.2.2.1 h)).imp id fun h' => ⟨h, h'⟩⟩
    rw [this]; exact hcl.2.2.2 j T hj.symm hE
  · rw [e]
    refine I.small_ok P _ ((card_union_le _ _).trans (by rw [card_singleton]; omega)) (fun x hx => ?_) j T hE
    exact I.not_needed P hP.valid v hh.1 x (union_subset_union_right (singleton_subset_iff.2 hg) hx)
end

/-! ### Loading the commits -/

/-- walks through frozen agents only do not return -/
theorem acyc_empty (P : State A G) (hP : I.Maximal P) (s : A → A) (hs : I.Succ P s) : I.Acyc P s fun _ => none := by
  have key : ∀ x y, Relation.TransGen (I.Step P s fun _ => none) x y → ∃ k, 0 < k ∧ s^[k] x = y ∧ ∀ l, l < k → I.Frozen P (s^[l] x) := by
    intro x y h
    have st : ∀ x y, I.Step P s (fun _ => none) x y → I.Frozen P x ∧ y = s x := by
      rintro x y (⟨α, h⟩ | h)
      · cases h
      · exact ⟨h, rfl⟩
    induction h with
    | single h =>
      obtain ⟨hf, rfl⟩ := st _ _ h
      exact ⟨1, one_pos, rfl, fun l hl => by obtain rfl : l = 0 := by omega
                                             exact hf⟩
    | tail _ h ih =>
      obtain ⟨k, h1, h2, h3⟩ := ih
      obtain ⟨hf, rfl⟩ := st _ _ h
      refine ⟨k + 1, by omega, by rw [Function.iterate_succ_apply', h2], fun l hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | rfl
      exacts [h3 l h, h2 ▸ hf]
  intro y hy
  obtain ⟨k, h1, h2, h3⟩ := key y y hy
  exact I.no_frozen_cycle P hP s (fun y g h h' => ⟨(hs y g h h').1, (hs y g h h').2.1⟩) y k h1 h3 h2

/-- the loading in which exactly the committed agents are loaded -/
noncomputable def comLoad (P : State A G) (C : A → Option A) (u : A) : Option (Arc A G) := (C u).map fun x => ⟨x, I.T3 x, I.cst P u x⟩

theorem comLoad_some (P : State A G) (C : A → Option A) (u : A) (α : Arc A G) (h : I.comLoad P C u = some α) :
    C u = some α.x ∧ α = ⟨α.x, I.T3 α.x, I.cst P u α.x⟩ := by
  unfold comLoad at h
  cases e : C u with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; cases h; exact ⟨rfl, rfl⟩

open Classical in
/-- `e(u)` holds the cost of the commit of `u` -/
noncomputable def comHold (P : State A G) (C : A → Option A) (i : A) : Finset G :=
  univ.filter fun g => ∃ u x, C u = some x ∧ I.cend P u = i ∧ g ∈ I.cst P u x

/-- **the commits can be loaded** -/
theorem coms_load (P : State A G) (C : A → Option A) (hO : I.Optimal P C) (s : A → A) (hs : I.Succ P s) :
    I.Load P (I.comLoad P C) ∅ ∧ I.Acyc P s (I.comLoad P C) := by
  classical
  have hP := hO.maximal
  have main : ∀ F : Finset A, I.Load P (fun u => if u ∈ F then I.comLoad P C u else none) ∅ ∧
      I.Acyc P s (fun u => if u ∈ F then I.comLoad P C u else none) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩, by simpa using I.acyc_empty P hP s hs⟩
    | @insert v F hvF ih =>
      cases e : I.comLoad P C v with
      | none =>
        have : (fun u => if u ∈ insert v F then I.comLoad P C u else none) = fun u => if u ∈ F then I.comLoad P C u else none := by
          funext u
          by_cases h : u = v
          · subst h; simp [e]
          · simp [h]
        rw [this]; exact ih
      | some α =>
        have : (fun u => if u ∈ insert v F then I.comLoad P C u else none) =
            Function.update (fun u => if u ∈ F then I.comLoad P C u else none) v (some α) := by
          funext u
          by_cases h : u = v
          · subst h; simp [e]
          · simp [h]
        rw [this]
        obtain ⟨hC, hα⟩ := I.comLoad_some P C v α e
        have hcm := hO.csys.com v _ hC
        have hf := I.commit_facts P hP.toRegular v _ hcm
        have hh := I.inU_host P v (Or.inr hcm.1)
        have hxa := hf.1
        refine ih.1.add ih.2 hP hs v α (by simp [hvF]) (Or.inr (Or.inr hcm.1)) ⟨fun h => ?_, fun h => ?_, Or.inl ?_⟩ ?_ (fun h => ?_) (fun m β _ h => ?_) (by simp)
        · rw [h] at hxa; exact I.K_ne_single v hcm.1.1.1 _ (hcm.1.2.symm.trans hxa)
        · have := I.inQ_card P _ h; rw [hxa] at this; simp at this
        · rw [hα]; exact ⟨hcm.2.1, hf.2.2.2.1⟩
        · obtain ⟨g, hg⟩ : (P (I.cend P v)).Nonempty := by
            rw [nonempty_iff_ne_empty]; intro h
            have h3 := hf.2.1
            rcases cend_eq_or hP.valid.toIsState hh with h' | h'
            · rw [h', hcm.1.2] at h; have := I.K_card v hcm.1.1.1; rw [h] at this; simp at this
            · have := I.inQ_card P _ h'; rw [h] at this; simp at this
          exact ⟨g, by rw [hα]; exact hcm.2.2.1 hg, I.sub_zone P v _ (I.desc_cend P hP.valid.toIsState v hh) hg⟩
        · exact absurd (singleton_injective (hxa.symm.trans h.2.2)) (I.ne_ab _)
        · split_ifs at h with hm
          obtain ⟨hC', hβ⟩ := I.comLoad_some P C m β h
          rw [hα, hβ]
          exact hO.csys.disj v m _ _ (fun e => hvF (e ▸ hm)) hC hC'
  simpa using main univ

theorem coms_hold (P : State A G) (C : A → Option A) (hO : I.Optimal P C) : I.Hold P (I.comLoad P C) ∅ (I.comHold P C) := by
  classical
  have hP := hO.maximal
  have hf := fun u x h => I.commit_facts P hP.toRegular u x (hO.csys.com u x h)
  have hh := fun u x h => I.inU_host P u (Or.inr (hO.csys.com u x h).1)
  have mem : ∀ i g, g ∈ I.comHold P C i ↔ ∃ u x, C u = some x ∧ I.cend P u = i ∧ g ∈ I.cst P u x := fun i g => by simp [comHold]
  have uq : ∀ u x m, C u = some x → I.InS P m ∨ I.InU P m → I.Desc P m (I.cend P u) → u = m := fun u x m h hm hd =>
    I.root_unique P hP u m _ (I.desc_cend P hP.valid.toIsState u (hh u x h)) hd (I.not_child P u (Or.inr (Or.inr (hO.csys.com u x h).1))) (I.not_child P m hm)
  refine ⟨fun i g hg => ?_, fun i j hij => disjoint_left.2 fun g hg hg' => ?_, fun i j T hij hE => ?_, fun m α h _ g hg => ?_, fun m hm h i hi => ?_, fun m α h _ hm => ?_⟩
  · obtain ⟨u, x, h, _, hg⟩ := (mem i g).1 hg; exact (hf u x h).2.2.1 hg
  · obtain ⟨u, x, h, h1, hg⟩ := (mem i g).1 hg
    obtain ⟨u', x', h', h1', hg'⟩ := (mem j g).1 hg'
    exact disjoint_left.1 (hO.csys.disj u u' x x' (fun e => hij (by rw [← h1, ← h1', e])) h h') hg hg'
  · by_cases hi : ∃ u x, C u = some x ∧ I.cend P u = i
    · obtain ⟨u, x, h, rfl⟩ := hi
      have : I.comHold P C (I.cend P u) = I.cst P u x := by
        ext g
        rw [mem]
        refine ⟨fun ⟨u', x', h', e, hg⟩ => ?_, fun hg => ⟨u, x, h, rfl, hg⟩⟩
        obtain rfl := uq u' x' u h' (Or.inr (Or.inr (hO.csys.com u x h).1)) (e ▸ I.desc_cend P hP.valid.toIsState u (hh u x h))
        rw [h] at h'; cases h'; exact hg
      rw [this, ← (hf u x h).2.2.2.2]
      exact (hO.csys.com u x h).2.1.2.2.2 j T hij.symm hE
    · have : I.comHold P C i = ∅ := eq_empty_of_forall_notMem fun g hg => by
        obtain ⟨u, x, h, h1, _⟩ := (mem i g).1 hg; exact hi ⟨u, x, h, h1⟩
      rw [this, union_empty]; exact hP.valid.v3 i j T hij hE
  · obtain ⟨h, e⟩ := I.comLoad_some P C m α h
    exact ⟨I.cend P m, (mem _ g).2 ⟨m, α.x, h, rfl, by rw [e] at hg; exact hg⟩⟩
  · refine eq_empty_of_forall_notMem fun g hg => ?_
    obtain ⟨u, x, h', rfl, _⟩ := (mem i g).1 hg
    obtain rfl := uq u x m h' hm hi
    simp [comLoad, h'] at h
  · obtain ⟨h, _⟩ := I.comLoad_some P C m α h
    have hl := (hO.csys.com m _ h).1
    exfalso
    rcases hm with hm | hm
    · have := hm.2.2.1; rw [hl.2, I.K_card m hl.1.1] at this; omega
    · exact I.K_ne_single m hl.1.1 _ (hl.2.symm.trans hm.2.2)

/-! ### Loading `S` and the soft agents -/

/-- a loading with commits and held goods, in which no agent of `S` lands -/
structure Good (P : State A G) (C : A → Option A) (s : A → A) (σ : A → Option (Arc A G)) (R : Finset A) (hb : A → Finset G) : Prop where
  L : I.Load P σ R
  ac : I.Acyc P s σ
  H : I.Hold P σ R hb
  com : I.Coms P C σ R
  sx : ∀ m α, σ m = some α → I.InS P m → ¬ I.Soft P α.x

/-- **`S` and the soft agents can be loaded** if there is no valid split -/
theorem small_load (P : State A G) (C : A → Option A) (hO : I.Optimal P C) (hns : ¬ I.HasSplit P) (s : A → A) (hs : I.Succ P s) :
    ∃ σ hb, I.Good P C s σ ∅ hb ∧ ∀ m, I.InS P m ∨ I.Soft P m → σ m ≠ none := by
  classical
  have hP := hO.maximal
  have main : ∀ n σ hb, I.Good P C s σ ∅ hb → ((∃ j, I.Soft P j ∧ σ j ≠ none) → ∀ m, I.InS P m → σ m ≠ none) →
      (univ.filter fun m => σ m = none).card = n → ∃ σ hb, I.Good P C s σ ∅ hb ∧ ∀ m, I.InS P m ∨ I.Soft P m → σ m ≠ none := by
    intro n
    induction n with
    | zero =>
      intro σ hb hg _ hn
      refine ⟨σ, hb, hg, fun m _ h => ?_⟩
      rw [card_eq_zero] at hn
      exact notMem_empty m (hn ▸ mem_filter.2 ⟨mem_univ m, h⟩)
    | succ n ih =>
      intro σ hb hg hph hn
      by_cases hall : ∀ m, I.InS P m ∨ I.Soft P m → σ m ≠ none
      · exact ⟨σ, hb, hg, hall⟩
      -- the next agent: in `S` if possible
      obtain ⟨v, hv, h0, hvS⟩ : ∃ v, (I.InS P v ∨ I.Soft P v) ∧ σ v = none ∧ (I.Soft P v → ∀ m, I.InS P m → σ m ≠ none) := by
        by_cases h : ∃ m, I.InS P m ∧ σ m = none
        · obtain ⟨m, h1, h2⟩ := h; exact ⟨m, Or.inl h1, h2, fun h => absurd h h1.2.2.2⟩
        · push Not at h hall
          obtain ⟨m, h1, h2⟩ := hall
          exact ⟨m, h1, h2, fun _ => h⟩
      have hv' : I.InS P v ∨ I.InU P v := hv.imp id Or.inl
      have hh := I.host_of P v hv'
      have hc : (P v).card ≤ 1 := hv.elim (·.2.2.1) fun h => by rw [h.2.2]; simp
      obtain ⟨α, ha, hD, hx⟩ := hg.H.exists_arc hP hns v hv' h0 (univ.filter fun j => I.Soft P j ∧ j ≠ v ∧ σ j = none) (fun j hj => by simpa using hj)
      have hl : I.Soft P α.x → σ α.x ≠ none := fun h e => hx ⟨by simpa using ⟨h, ha.1, e⟩, fun e' => by
        have := (I.arc_two P hP v hh α ha).2
        rw [e', cend_one hP.valid.toIsState hh hc] at this; omega⟩
      have hm := hg.L.meets hg.ac hg.H hg.com hO hs v hv' α ha hD hl
      have hadd := hg.L.add hg.ac hP hs v α h0 hv' ha hm hl (fun m β h e => hg.H.pile_cost α.D hD m β h e) (by simp)
      have hbv : hb v = ∅ := hg.H.zone v hv' h0 v .refl
      have old : ∀ m, σ m ≠ none → m ≠ v := fun m h e => h (e ▸ h0)
      refine ih (Function.update σ v (some α)) (Function.update hb v α.D) ⟨hadd.1, hadd.2, ?_, fun u x h => ?_, fun m β h hS => ?_⟩ (fun ⟨j, hj, hjl⟩ m hmS => ?_) ?_
      · refine ⟨fun i => ?_, fun i j hij => ?_, fun i j T hij hE => ?_, fun m β h _ g hgD => ?_, fun m hm' h i hi => ?_, fun m β h _ hm' => ?_⟩
        · by_cases e : i = v
          · rw [e, Function.update_self]; exact hD.trans (filter_subset _ _)
          · rw [Function.update_of_ne e]; exact hg.H.sub i
        · have key : ∀ i, Disjoint α.D (hb i) := fun i => disjoint_left.2 fun g h h' => ((mem_pile ..).1 (hD h)).2 i h'
          by_cases e : i = v <;> by_cases e' : j = v
          · exact absurd (e.trans e'.symm) hij
          · rw [e, Function.update_self, Function.update_of_ne e']; exact key j
          · rw [e', Function.update_self, Function.update_of_ne e]; exact (key i).symm
          · rw [Function.update_of_ne e, Function.update_of_ne e']; exact hg.H.disj i j hij
        · by_cases e : i = v
          · subst e; rw [Function.update_self]; exact small_holds hP i hv α ha hm j T hij hE
          · rw [Function.update_of_ne e]; exact hg.H.ok i j T hij hE
        · by_cases e : m = v
          · subst e; rw [Function.update_self] at h; cases h
            exact ⟨m, by rw [Function.update_self]; exact hgD⟩
          · rw [Function.update_of_ne e] at h
            obtain ⟨i, hi⟩ := hg.H.cov m β h (notMem_empty _) g hgD
            exact ⟨i, by rw [Function.update_of_ne (fun e => by rw [e, hbv] at hi; exact notMem_empty _ hi)]; exact hi⟩
        · have e : m ≠ v := fun e => by rw [e, Function.update_self] at h; cases h
          rw [Function.update_of_ne e] at h
          rw [Function.update_of_ne]
          · exact hg.H.zone m hm' h i hi
          · rintro rfl
            exact e (I.root_unique P hP m i i hi .refl (I.not_child P m hm') (I.not_child P i hv'))
        · by_cases e : m = v
          · subst e; rw [Function.update_self] at h ⊢; cases h; exact subset_rfl
          · rw [Function.update_of_ne e] at h ⊢; exact hg.H.own m β h (notMem_empty _) hm'
      · have := hg.com u x h
        exact ⟨by rw [Function.update_of_ne (old u (by rw [this.1]; simp))]; exact this.1, this.2⟩
      · by_cases e : m = v
        · subst e; rw [Function.update_self] at h; cases h
          intro hj; exact hl hj |>.elim (by
            by_contra h'; exact hph ⟨_, hj, h'⟩ m hS h0)
        · rw [Function.update_of_ne e] at h; exact hg.sx m β h hS
      · by_cases e : m = v
        · rw [e, Function.update_self]; simp
        · rw [Function.update_of_ne e]
          by_cases e' : j = v
          · exact hvS (e' ▸ hj) m hmS
          · rw [Function.update_of_ne e'] at hjl; exact hph ⟨j, hj, hjl⟩ m hmS
      · have : (univ.filter fun m => Function.update σ v (some α) m = none) = (univ.filter fun m => σ m = none).erase v := by
          ext m
          by_cases e : m = v
          · subst e; simp
          · simp [Function.update_of_ne e, e]
        rw [this, card_erase_of_mem (by simpa using h0), hn]; rfl
  obtain ⟨h1, h2⟩ := I.coms_load P C hO s hs
  have hcom : I.Coms P C (I.comLoad P C) ∅ := fun u x h => ⟨by simp [comLoad, h], notMem_empty _⟩
  have hlz : ∀ m, I.comLoad P C m ≠ none → I.Lazy P m := fun m h => by
    obtain ⟨α, e⟩ := Option.ne_none_iff_exists'.1 h
    exact (hO.csys.com m _ (I.comLoad_some P C m α e).1).1
  refine main _ _ _ ⟨h1, h2, I.coms_hold P C hO, hcom, fun m α h hS => ?_⟩ (fun ⟨j, hj, h⟩ => ?_) rfl
  · have := hlz m (by rw [h]; simp)
    have h' := hS.2.2.1; rw [this.2, I.K_card m this.1.1] at h'; omega
  · exact absurd ((hlz j h).2.symm.trans hj.2.2) (I.K_ne_single j hj.1.1 _)

end Core
end EFX.K4
