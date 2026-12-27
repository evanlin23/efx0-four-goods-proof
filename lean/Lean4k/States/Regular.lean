import Lean4k.States.Swap
/-! # States: regular states and the kinds of agents (Definition 3.4, Lemmas 3.6 and 3.7) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- a good of `J` or of the base of a free agent. In a regular state it is not needed. -/
def Loose (P : State A G) (g : G) : Prop := g ∈ J P ∨ ∃ i, I.Free P i ∧ g ∈ P i

/-- goods of `J` and of the bases of free agents are not needed -/
theorem loose_not_needed (P : State A G) (hP : I.Valid P) (g : G) (h : I.Loose P g) : ¬ I.Needed P g := by
  rcases h with h | ⟨i, hi, hg⟩
  · exact hP.v1 g h
  · by_cases h2 : 2 ≤ (P i).card
    · exact hP.v2 i h2 g hg
    · intro hn
      have h1 : (P i).card = 1 := by have := card_pos.2 ⟨g, hg⟩; omega
      obtain ⟨x, hx⟩ := card_eq_one.1 h1
      rw [hx, mem_singleton] at hg
      subst hg
      exact hi ⟨g, hx, hn⟩

theorem mem_J (P : State A G) (g : G) : g ∈ J P ↔ ∀ i, g ∉ P i := by simp [J]



/-- the picks one after another: every agent of `W` prefers only goods that are taken -/
theorem picks (P₀ : State A G) (W₀ : Finset A) (h0 : ∀ i, P₀ i = ∅ ∨ ∃ g ∈ I.R i, P₀ i = {g}) (he : ∀ i, i ∉ W₀ → P₀ i = ∅)
    (hd : ∀ i j, i ≠ j → Disjoint (P₀ i) (P₀ j)) (hb : ∀ i ∈ W₀, ∀ g, I.val i (P₀ i) < I.v i g → ∃ j, g ∈ P₀ j) (W : Finset A) :
    ∃ P : State A G, (∀ i ∈ W₀, P i = P₀ i) ∧ (∀ i, P i = ∅ ∨ ∃ g ∈ I.R i, P i = {g}) ∧ (∀ i, i ∉ W₀ → i ∉ W → P i = ∅) ∧
      (∀ i j, i ≠ j → Disjoint (P i) (P j)) ∧ ∀ i, i ∈ W₀ ∨ i ∈ W → ∀ g, I.val i (P i) < I.v i g → ∃ j, g ∈ P j := by
  induction W using Finset.induction_on with
  | empty => exact ⟨P₀, fun _ _ => rfl, h0, fun i h _ => he i h, hd, fun i hi g hg => hb i (by simpa using hi) g hg⟩
  | insert x W hx ih =>
    obtain ⟨P, p0, p1, p2, p3, p4⟩ := ih
    by_cases hx0 : x ∈ W₀
    · refine ⟨P, p0, p1, fun i h h' => p2 i h (fun hh => h' (mem_insert_of_mem hh)), p3, fun i hi => p4 i ?_⟩
      rcases hi with hi | hi
      · exact Or.inl hi
      · rcases mem_insert.1 hi with rfl | hi
        exacts [Or.inl hx0, Or.inr hi]
    have hPx : P x = ∅ := p2 x hx0 hx
    set F := (I.R x).filter fun g => ∀ j, g ∉ P j with hF
    by_cases hne : F.Nonempty
    · obtain ⟨g, hg, hmax⟩ := exists_max_image F (I.v x) hne
      simp only [hF, mem_filter] at hg hmax
      have hmono : ∀ j, P j ⊆ Function.update P x {g} j := by
        intro j; by_cases hj : j = x
        · subst hj; rw [hPx]; exact empty_subset _
        · rw [Function.update_of_ne hj]
      refine ⟨Function.update P x {g}, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi; rw [Function.update_of_ne (by rintro rfl; exact hx0 hi)]; exact p0 i hi
      · intro i; by_cases hi : i = x
        · subst hi; rw [Function.update_self]; exact Or.inr ⟨g, hg.1, rfl⟩
        · rw [Function.update_of_ne hi]; exact p1 i
      · intro i h h'
        rw [mem_insert, not_or] at h'
        rw [Function.update_of_ne h'.1]; exact p2 i h h'.2
      · intro i j hij
        by_cases hi : i = x
        · subst hi
          rw [Function.update_self, Function.update_of_ne hij.symm, disjoint_singleton_left]; exact hg.2 j
        · by_cases hj : j = x
          · subst hj
            rw [Function.update_self, Function.update_of_ne hi, disjoint_singleton_right]; exact hg.2 i
          · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact p3 i j hij
      · intro i hi g' hg'
        by_cases hix : i = x
        · subst hix
          rw [Function.update_self, val_single] at hg'
          by_contra hcon
          push Not at hcon
          have := hmax g' ⟨(I.pos_iff i g').1 (by omega), fun j hj => hcon j (hmono j hj)⟩
          omega
        · rw [Function.update_of_ne hix] at hg'
          have hi' : i ∈ W₀ ∨ i ∈ W := hi.imp id fun h => (mem_insert.1 h).resolve_left hix
          obtain ⟨j, hj⟩ := p4 i hi' g' hg'
          exact ⟨j, hmono j hj⟩
    · refine ⟨P, p0, p1, fun i h h' => p2 i h (fun hh => h' (mem_insert_of_mem hh)), p3, fun i hi g hg => ?_⟩
      have hi' : i = x ∨ i ∈ W₀ ∨ i ∈ W := by
        rcases hi with hi | hi
        · exact Or.inr (Or.inl hi)
        · exact (mem_insert.1 hi).imp id Or.inr
      rcases hi' with rfl | hi'
      · by_contra hcon
        push Not at hcon
        exact hne ⟨g, by simp only [hF, mem_filter]; exact ⟨(I.pos_iff i g).1 (by omega), hcon⟩⟩
      · exact p4 i hi' g hg

theorem regular_exists : ∃ P : State A G, I.Regular P := by
  classical
  -- one mild agent for each top
  let rep : A → A := fun i => if h : ∃ z, I.Mild z ∧ I.a z = I.a i then h.choose else i
  have hrep : ∀ i, I.Mild i → I.Mild (rep i) ∧ I.a (rep i) = I.a i := by
    intro i hi
    have h : ∃ z, I.Mild z ∧ I.a z = I.a i := ⟨i, hi, rfl⟩
    simp only [rep, dif_pos h]; exact h.choose_spec
  have hcongr : ∀ i j, I.Mild i → I.a i = I.a j → rep i = rep j := by
    intro i j hi hij
    have h : ∃ z, I.Mild z ∧ I.a z = I.a i := ⟨i, hi, rfl⟩
    have h' : ∃ z, I.Mild z ∧ I.a z = I.a j := ⟨i, hi, hij⟩
    simp only [rep, dif_pos h, dif_pos h']
    congr 1
    simp only [hij]
  let W₀ : Finset A := univ.filter fun i => I.Mild i ∧ rep i = i
  let P₀ : State A G := fun i => if I.Mild i ∧ rep i = i then {I.a i} else ∅
  have hP₀ : ∀ i, (I.Mild i ∧ rep i = i) → P₀ i = {I.a i} := fun i h => if_pos h
  have hP₀' : ∀ i, ¬ (I.Mild i ∧ rep i = i) → P₀ i = ∅ := fun i h => if_neg h
  obtain ⟨P, p0, p1, _, p3, p4⟩ := I.picks P₀ W₀
    (fun i => by
      by_cases h : I.Mild i ∧ rep i = i
      · exact Or.inr ⟨_, I.aR i, hP₀ i h⟩
      · exact Or.inl (hP₀' i h))
    (fun i hi => hP₀' i (by simpa [W₀] using hi))
    (fun i j hij => by
      by_cases h : I.Mild i ∧ rep i = i
      · by_cases h' : I.Mild j ∧ rep j = j
        · rw [hP₀ i h, hP₀ j h', disjoint_singleton]
          intro e; exact hij (h.2.symm.trans ((hcongr i j h.1 e).trans h'.2))
        · rw [hP₀' j h']; exact disjoint_empty_right _
      · rw [hP₀' i h]; exact disjoint_empty_left _)
    (fun i hi g hg => by
      have h : I.Mild i ∧ rep i = i := by simpa [W₀] using hi
      rw [hP₀ i h, val_single] at hg
      have := (I.mem_R i g).1 ((I.pos_iff i g).1 (by omega))
      have := I.hab i; have := I.hbc i; have := I.vd_le i
      rcases ‹g = _ ∨ _› with rfl | rfl | rfl | rfl <;> omega)
    univ
  have hneed : ∀ i g, I.IsEdge i (P i) {g} → ∃ j, g ∈ P j := by
    intro i g h
    have := h.2.1
    rw [val_single] at this
    exact p4 i (Or.inr (mem_univ i)) g this
  have hcard : ∀ i, (P i).card ≤ 1 := by
    intro i; rcases p1 i with h | ⟨g, _, h⟩ <;> rw [h] <;> simp
  refine ⟨P, ⟨⟨fun i => ?_, p3⟩, ?_, ?_, ?_⟩, fun i => ?_, ?_⟩
  · rcases p1 i with h | ⟨g, hg, h⟩ <;> rw [h]
    exacts [empty_subset _, I.sub1 i hg]
  · rintro g hg ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hneed i g hi
    exact (mem_J P g).1 hg j hj
  · intro i h2; have := hcard i; omega
  · intro i j T _ hT hss
    have := card_lt_card hss; have := hcard i; have := card_pos.2 (I.edge_nonempty j _ T hT); omega
  · rcases p1 i with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  · intro i hi
    have h := hrep i hi.1
    have hr : rep (rep i) = rep i := hcongr (rep i) i h.1 h.2
    have hW : rep i ∈ W₀ := by simp only [W₀, mem_filter, mem_univ, true_and]; exact ⟨h.1, hr⟩
    exact ⟨rep i, h.1, by rw [p0 _ hW]; exact hP₀ _ ⟨h.1, hr⟩, h.2⟩

theorem K_card (i : A) (h4 : ¬ I.Rank3 i) : (I.K i).card = 2 := card_pair (fun e => h4 e.symm)

theorem K_ne_single (i : A) (h4 : ¬ I.Rank3 i) (g : G) : I.K i ≠ {g} := fun h => by
  have := I.K_card i h4; rw [h] at this; simp at this

/-- no good is worth more than `a` -/
theorem v_le_a (i : A) (g : G) : I.v i g ≤ I.v i (I.a i) := by
  by_cases h : 0 < I.v i g
  · have := I.hab i; have := I.hbc i; have := I.vd_le i
    rcases (I.mem_R i g).1 ((I.pos_iff i g).1 h) with rfl | rfl | rfl | rfl <;> omega
  · omega

/-- an agent with the base {a} has no needs -/
theorem no_need_a (i : A) (g : G) : ¬ I.IsEdge i {I.a i} {g} := fun h => by
  have := h.2.1; rw [val_single, val_single] at this; have := I.v_le_a i g; omega

/-- an agent whose base is worth less than `a` needs `a` -/
theorem need_a (i : A) (B : Finset G) (h : I.val i B < I.v i (I.a i)) : I.IsEdge i B {I.a i} := by
  rw [isEdge_iff]
  refine ⟨I.sub1 i (I.aR i), fun g hg hB => ?_, by rwa [val_single], fun g hg => ?_⟩
  · rw [mem_singleton] at hg; subst hg
    have := I.val_mono i (singleton_subset_iff.2 hB); rw [val_single] at this; omega
  · rw [mem_singleton] at hg; subst hg; rw [val_single]; omega

theorem unique_holder (P : State A G) (hP : I.IsState P) {g : G} {x y : A} (hx : g ∈ P x) (hy : g ∈ P y) : x = y := by
  by_contra h; exact disjoint_left.1 (hP.disj x y h) hx hy

/-- no good of `B_o ∪ J` is needed if `o` is free -/
theorem not_needed (P : State A G) (hP : I.Valid P) (o : A) (ho : I.Free P o) (g : G) (hg : g ∈ P o ∪ J P) : ¬ I.Needed P g :=
  I.loose_not_needed P hP g ((mem_union.1 hg).elim (fun h => Or.inr ⟨o, ho, h⟩) Or.inl)

theorem free_of_card (P : State A G) (q : A) (h : 2 ≤ (P q).card) : I.Free P q := by
  rintro ⟨g, hg, _⟩; rw [hg] at h; simp at h

/-- an edge inside `B_o ∪ J` for a free agent `o` has at least two goods -/
theorem two_goods (P : State A G) (hP : I.Valid P) (o : A) (ho : I.Free P o) (x : A) (T : Finset G) (hE : I.IsEdge x (P x) T)
    (hT : T ⊆ P o ∪ J P) : 2 ≤ T.card := by
  by_contra hc
  have h0 := card_pos.2 (I.edge_nonempty x _ T hE)
  obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
  exact I.not_needed P hP o ho g (hT (mem_singleton_self g)) ⟨x, hE⟩

/-- a bundle of at most two goods, none of them needed, strictly contains no edge -/
theorem small_ok (P : State A G) (S : Finset G) (hc : S.card ≤ 2) (hn : ∀ g ∈ S, ¬ I.Needed P g) (j : A) (T : Finset G)
    (hE : I.IsEdge j (P j) T) : ¬ T ⊂ S := by
  intro hss
  have h1 := card_lt_card hss
  have h0 := card_pos.2 (I.edge_nonempty j _ T hE)
  obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
  exact hn g (hss.1 (mem_singleton_self g)) ⟨j, hE⟩

/-! ### Lemma 3.7 (kinds) -/

/-- (a) no good of `B_m ∪ J` is needed if `m` is free, an edge in `B_m ∪ J` has at least two goods, and a set of at most two goods of
`B_m ∪ J` strictly contains no edge -/
theorem kinds_a (P : State A G) (hP : I.Regular P) (m : A) (hm : I.Free P m) :
    (∀ g ∈ P m ∪ J P, ¬ I.Needed P g) ∧ (∀ x T, I.IsEdge x (P x) T → T ⊆ P m ∪ J P → 2 ≤ T.card) ∧
    ∀ S, S ⊆ P m ∪ J P → S.card ≤ 2 → ∀ x T, I.IsEdge x (P x) T → ¬ T ⊂ S :=
  ⟨I.not_needed P hP.valid m hm, fun x T => I.two_goods P hP.valid m hm x T,
    fun S hS hc => I.small_ok P S hc fun g hg => I.not_needed P hP.valid m hm g (hS hg)⟩

theorem low_need (P : State A G) (i : A) (h : I.Low P i) : I.IsEdge i (P i) {I.a i} := I.need_a i _ h.2

theorem Leader.no_need {I : Core A G} {P : State A G} {z : A} (h : I.Leader P z) (g : G) : ¬ I.IsEdge z (P z) {g} := by
  rw [h.2.1]; exact I.no_need_a z g

theorem Leader.frozen {I : Core A G} {P : State A G} {z : A} (h : I.Leader P z) : I.Frozen P z := by
  obtain ⟨_, hz, i, hi, ha⟩ := h
  exact ⟨I.a z, hz, i, ha ▸ I.low_need P i hi⟩

theorem Leader.not_low {I : Core A G} {P : State A G} {z : A} (h : I.Leader P z) : ¬ I.Low P z := fun h' => by
  have := h'.2; rw [h.2.1, val_single] at this; omega

/-- (b) a low agent needs its top, which is the base of a leader; leaders are frozen and need no good -/
theorem kinds_b (P : State A G) (hP : I.Regular P) : (∀ i, I.Low P i → I.IsEdge i (P i) {I.a i} ∧ ∃ z, I.Leader P z ∧ I.a z = I.a i) ∧
    ∀ z, I.Leader P z → I.Frozen P z ∧ ∀ g, ¬ I.IsEdge z (P z) {g} :=
  ⟨fun i hi => ⟨I.low_need P i hi, by
    obtain ⟨z, h1, h2, h3⟩ := hP.top i hi; exact ⟨z, ⟨h1, h2, i, hi, h3.symm⟩, h3⟩⟩, fun z hz => ⟨hz.frozen, hz.no_need⟩⟩

theorem Pair.tab {I : Core A G} {P : State A G} {q : A} (h : I.Pair P q) (hP : I.Regular P) : I.Tab q (P q) :=
  I.tab_of_live q _ (hP.adm q) h.1 h.2.1 h.2.2

theorem Lazy.card {I : Core A G} {P : State A G} {u : A} (h : I.Lazy P u) : (P u).card = 2 := by rw [h.2]; exact I.K_card u h.1.1

/-- (c) an agent that has an edge is frozen, small, lazy or a pair agent -/
theorem kinds_c (P : State A G) (x : A) (h : I.Live P x) : I.Frozen P x ∨ I.Small P x ∨ I.Lazy P x ∨ I.Pair P x := by
  by_cases hf : I.Frozen P x
  · exact Or.inl hf
  by_cases h1 : (P x).card ≤ 1
  · exact Or.inr (Or.inl ⟨hf, h1⟩)
  by_cases hl : I.Lazy P x
  · exact Or.inr (Or.inr (Or.inl hl))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, h, hl⟩))

theorem live_of_edge (P : State A G) (x : A) (T : Finset G) (h : I.IsEdge x (P x) T) : I.Live P x := fun hs => I.no_edge_safe x _ T hs h

/-- (c) lazy agents are free and have two goods -/
theorem Lazy.free {I : Core A G} {P : State A G} {u : A} (h : I.Lazy P u) : I.Free P u := I.free_of_card P u h.card.ge

theorem Pair.free {I : Core A G} {P : State A G} {q : A} (h : I.Pair P q) : I.Free P q := I.free_of_card P q h.1

/-- (c) pair agents are free, have two goods and need no good; `E_q` is their only edge, it has two goods and contains `t_q` -/
theorem Pair.facts {I : Core A G} {P : State A G} {q : A} (h : I.Pair P q) (hP : I.Regular P) : (P q).card = 2 ∧
    (∀ g, ¬ I.IsEdge q (P q) {g}) ∧ (∀ T, I.IsEdge q (P q) T ↔ T = I.E P q) ∧ (I.E P q).card = 2 ∧ I.tq P q ∈ I.E P q := by
  have hf := I.tab_facts q _ (h.tab hP)
  have he := fun T => I.tab_edge q _ T (h.tab hP)
  refine ⟨hf.2.2.1, fun g hg => ?_, he, hf.2.2.2.1, hf.2.2.2.2.1⟩
  have h2 := hf.2.2.2.1
  rw [← (he _).1 hg] at h2; simp at h2

theorem Soft.small {I : Core A G} {P : State A G} {j : A} (h : I.Soft P j) : I.Small P j := ⟨h.2.1, by rw [h.2.2]; simp⟩

/-- (d) a soft agent has the edges `{a}` and `K`, and a lazy agent has the only edge `{a}` -/
theorem Soft.edge {I : Core A G} {P : State A G} {j : A} (h : I.Soft P j) (T : Finset G) :
    I.IsEdge j (P j) T ↔ T = {I.a j} ∨ T = I.K j := by
  rw [h.2.2, I.edge_b j h.1.1]; have := h.1.2.1; tauto

theorem Lazy.edge {I : Core A G} {P : State A G} {j : A} (h : I.Lazy P j) (T : Finset G) : I.IsEdge j (P j) T ↔ T = {I.a j} := by
  rw [h.2, I.edge_lazy j h.1]

theorem Soft.low {I : Core A G} {P : State A G} {j : A} (h : I.Soft P j) : I.Low P j :=
  ⟨h.1, by rw [h.2.2, val_single]; exact I.hab j⟩
theorem Lazy.low {I : Core A G} {P : State A G} {j : A} (h : I.Lazy P j) : I.Low P j :=
  ⟨h.1, (I.bK j h.1 _ (Or.inr h.2)).2.2.2⟩

/-- an edge with at least two goods of a soft or lazy agent: the agent is soft, and the edge is `K` -/
theorem soft_of_two (P : State A G) (j : A) (h : I.Soft P j ∨ I.Lazy P j) (T : Finset G) (hE : I.IsEdge j (P j) T) (h2 : 2 ≤ T.card) :
    I.Soft P j ∧ T = I.K j := by
  rcases h with h | h
  · refine ⟨h, ((h.edge T).1 hE).resolve_left ?_⟩; rintro rfl; simp at h2
  · rw [(h.edge T).1 hE] at h2; simp at h2

/-- a frozen agent has one good -/
theorem Frozen.card {I : Core A G} {P : State A G} {y : A} (h : I.Frozen P y) : (P y).card = 1 := by
  obtain ⟨g, hg, _⟩ := h; rw [hg]; simp

end Core
end EFX.K4
