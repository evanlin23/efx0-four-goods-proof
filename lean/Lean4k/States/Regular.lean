import Lean4k.States.Scale
/-! # States: regular states -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)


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
    exact ⟨rep i, ⟨h.1, by rw [p0 _ hW]; exact hP₀ _ ⟨h.1, hr⟩⟩, h.2⟩

theorem K_card (i : A) (h4 : ¬ I.Rank3 i) : (I.K i).card = 2 := card_pair (fun e => h4 e.symm)

theorem K_ne_single (i : A) (h4 : ¬ I.Rank3 i) (g : G) : I.K i ≠ {g} := fun h => by
  have := I.K_card i h4; rw [h] at this; simp at this

/-- members of U are free, low, and their only need is their top -/
theorem inU_facts (P : State A G) (u : A) (h : I.InU P u) :
    I.Mild u ∧ I.Free P u ∧ I.Low P u ∧ I.phi u (P u) = 0 ∧ (∀ T, I.Hard P u T ↔ T = {I.a u}) := by
  rcases h with h | h
  · have hm := h.1
    have hb := I.bK u hm (P u) (Or.inl h.2.2)
    refine ⟨hm, h.2.1, ⟨hm, hb.2.2.2⟩, hb.1, fun T => ?_⟩
    unfold Hard
    rw [h.2.2, I.edge_b u hm.1]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd ⟨h, h1.1⟩ h2
    · rintro rfl
      exact ⟨Or.inl rfl, fun h2 => I.K_ne_single u hm.1 _ h2.2.symm⟩
  · have hm := h.1
    have hb := I.bK u hm (P u) (Or.inr h.2)
    refine ⟨hm, ?_, ⟨hm, hb.2.2.2⟩, hb.1, fun T => ?_⟩
    · rintro ⟨g, hg, _⟩; exact I.K_ne_single u hm.1 g (h.2.symm.trans hg)
    · unfold Hard
      rw [h.2, I.edge_lazy u hm]
      exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, fun h2 => I.K_ne_single u hm.1 _ (h.2.symm.trans h2.1.2.2)⟩⟩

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

/-- if `low_t ≠ ∅` then `z_t` exists, is unique, is frozen and has no needs -/
theorem zt_facts (P : State A G) (hP : I.Regular P) (t : G) (h : I.LowT P t) :
    ∃ z, I.Zt P z ∧ I.a z = t ∧ I.Frozen P z ∧ (∀ g, ¬ I.IsEdge z (P z) {g}) ∧ ∀ y, t ∈ P y → y = z := by
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨z, hz, ha⟩ := hP.top i hi
  refine ⟨z, hz, ha, ⟨I.a z, hz.2, i, by rw [ha]; exact I.need_a i _ hi.2⟩, fun g => by rw [hz.2]; exact I.no_need_a z g, fun y hy => ?_⟩
  exact I.unique_holder P hP.valid.toIsState hy (by rw [hz.2, ha]; exact mem_singleton_self _)



/-- no good of `B_o ∪ J` is needed if `o` is free -/
theorem not_needed (P : State A G) (hP : I.Valid P) (o : A) (ho : I.Free P o) (g : G) (hg : g ∈ P o ∪ J P) : ¬ I.Needed P g :=
  I.loose_not_needed P hP g ((mem_union.1 hg).elim (fun h => Or.inr ⟨o, ho, h⟩) Or.inl)

theorem hard_not_U (P : State A G) (x : A) (T : Finset G) (h : I.Hard P x T) (h2 : 2 ≤ T.card) : ¬ I.InU P x := fun hU => by
  have := ((I.inU_facts P x hU).2.2.2.2 T).1 h
  rw [this] at h2; simp at h2

/-- a hard edge makes its owner live -/
theorem hard_live (P : State A G) (x : A) (T : Finset G) (h : I.Hard P x T) : I.Live P x := fun hs => I.no_edge_safe x _ T hs h.1


theorem inQ_card (P : State A G) (q : A) (h : I.InQ P q) : (P q).card = 2 := (I.tab_facts q _ h).2.2.1
theorem E_card (P : State A G) (q : A) (h : I.InQ P q) : (I.E P q).card = 2 := (I.tab_facts q _ h).2.2.2.1
theorem tq_mem (P : State A G) (q : A) (h : I.InQ P q) : I.tq P q ∈ I.E P q := (I.tab_facts q _ h).2.2.2.2.1

theorem lazy_not_Q (P : State A G) (u : A) (h : I.Lazy P u) : ¬ I.InQ P u := by
  intro hq
  have hn := I.tab_num u _ hq
  have hm := h.1.2
  have hv : I.val u (P u) = I.v u (I.c u) + I.v u (I.d u) := by rw [h.2, I.val_K u h.1.1]
  have ha : I.a u ∉ P u := by
    rw [h.2, K, mem_insert, mem_singleton, not_or]; exact ⟨I.ne_ac u, I.ne_ad u⟩
  have := hn.2.1 ha; omega

theorem inU_not_Q (P : State A G) (u : A) (h : I.InU P u) : ¬ I.InQ P u := h.elim
  (fun h hq => by have := I.inQ_card P u hq; rw [h.2.2] at this; simp at this) (I.lazy_not_Q P u)

theorem inS_not_Q (P : State A G) (o : A) (h : I.InS P o) : ¬ I.InQ P o := fun hq => by
  have := I.inQ_card P o hq; have := h.2.2.1; omega

/-- a *host*: a free agent with at most two goods. At a maximal state the last part, no returning chain of children, holds for every
agent (`no_child_cycle`) -/
def Host (P : State A G) (m : A) : Prop := I.Free P m ∧ (P m).card ≤ 2 ∧ ¬ Relation.TransGen (I.Child P) m m

theorem inU_host (P : State A G) (m : A) (h : I.InU P m) : I.Host P m := by
  refine ⟨(I.inU_facts P m h).2.1, ?_, fun hc => ?_⟩
  on_goal 2 => obtain ⟨_, _, hy⟩ := Relation.TransGen.tail'_iff.1 hc; exact I.inU_not_Q P m h hy.1
  rcases h with h | h
  · rw [h.2.2]; simp
  · rw [h.2, I.K_card m h.1.1]

theorem inS_host (P : State A G) (m : A) (h : I.InS P m) : I.Host P m :=
  ⟨h.1, h.2.2.1.trans one_le_two, fun hc => by obtain ⟨_, _, hy⟩ := Relation.TransGen.tail'_iff.1 hc; exact I.inS_not_Q P m h hy.1⟩

theorem host_of (P : State A G) (m : A) (h : I.InS P m ∨ I.InU P m) : I.Host P m := h.elim (I.inS_host P m) (I.inU_host P m)

/-- the agents of `S ∪ U` are not children -/
theorem not_child (P : State A G) (m : A) (h : I.InS P m ∨ I.InU P m) (y : A) : ¬ I.Child P y m := fun hy =>
  h.elim (fun h => I.inS_not_Q P m h hy.1) fun h => I.inU_not_Q P m h hy.1

/-- a live agent is frozen, or in `S`, or in `U`, or in `Q` -/
theorem live_cases (P : State A G) (hP : I.Regular P) (x : A) (h : I.Live P x) : I.Frozen P x ∨ I.InS P x ∨ I.InU P x ∨ I.InQ P x := by
  by_cases hf : I.Frozen P x
  · exact Or.inl hf
  by_cases hU : I.InU P x
  · exact Or.inr (Or.inr (Or.inl hU))
  by_cases h1 : (P x).card ≤ 1
  · exact Or.inr (Or.inl ⟨hf, h, h1, fun hs => hU (Or.inl hs)⟩)
  · exact Or.inr (Or.inr (Or.inr (I.tab_of_live x _ (hP.adm x) (by omega) h fun hk => hU (Or.inr hk))))

theorem free_of_card (P : State A G) (q : A) (h : 2 ≤ (P q).card) : I.Free P q := by
  rintro ⟨g, hg, _⟩; rw [hg] at h; simp at h

/-! ### Chains -/

theorem nextC_some (P : State A G) (y q : A) (h : I.nextC P y = some q) : I.InQ P q ∧ I.E P q = P y := by
  unfold nextC at h
  split_ifs at h with hex
  · rw [Option.some.injEq] at h; rw [← h]; exact hex.choose_spec

theorem nextC_none (P : State A G) (y : A) : I.nextC P y = none ↔ ¬ ∃ q, I.InQ P q ∧ I.E P q = P y := by
  unfold nextC; split_ifs with h <;> simp [h]

theorem nextC_child (P : State A G) (y q : A) (h : I.nextC P y = some q) : I.Child P y q := by
  have := I.nextC_some P y q h; exact ⟨this.1, this.2 ▸ subset_union_left⟩

/-- chains end -/
theorem chain_ends (P : State A G) (hP : I.IsState P) (u : A) (hu : ¬ Relation.TransGen (I.Child P) u u) : ∃ z, I.ChainEnd P u z := by
  by_contra hno
  let f : A → A := fun y => (I.nextC P y).getD y
  have reach : ∀ n, Relation.ReflTransGen (fun x y => I.nextC P x = some y) u (f^[n] u) ∧ I.nextC P (f^[n] u) = some (f^[n+1] u) := by
    have st : ∀ y, Relation.ReflTransGen (fun x y => I.nextC P x = some y) u y → I.nextC P y = some (f y) := fun y hy => by
      cases h : I.nextC P y with
      | none => exact absurd ⟨y, hy, h⟩ hno
      | some q => simp [f, h]
    intro n
    induction n with
    | zero => exact ⟨.refl, st u .refl⟩
    | succ n ih =>
      have h := ih.1.tail ih.2
      exact ⟨h, by rw [Function.iterate_succ_apply' f (n+1)]; exact st _ h⟩
  have back : ∀ i j, f^[i] u = f^[i+(j+1)] u → False := by
    intro i
    induction i with
    | zero =>
      intro j h
      have := I.nextC_child P _ _ (reach j).2
      rw [Nat.zero_add] at h; rw [← h] at this
      exact hu (.tail' (Relation.ReflTransGen.mono (fun _ _ h => I.nextC_child P _ _ h) _ _ (reach j).1) this)
    | succ i ih =>
      intro j h
      have h1 := I.nextC_some P _ _ (reach i).2
      have h2 := I.nextC_some P _ _ (reach (i+(j+1))).2
      rw [show i + (j+1) + 1 = i + 1 + (j+1) by omega, ← h] at h2
      obtain ⟨g, hg⟩ := card_pos.1 (by rw [I.E_card P _ h1.1]; omega : 0 < (I.E P (f^[i+1] u)).card)
      exact ih j (I.unique_holder P hP (h1.2 ▸ hg) (h2.2 ▸ hg))
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => f^[k] u
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact back i (j - i - 1) (by rw [show i + (j - i - 1 + 1) = j by omega]; exact he)
  · exact back j (i - j - 1) (by rw [show j + (i - j - 1 + 1) = i by omega]; exact he.symm)

section
variable {I} {P : State A G} (hP : I.IsState P) {m : A} (hm : I.Host P m)
include hP hm

theorem chainEnd_cend : I.ChainEnd P m (I.cend P m) := by
  have h := I.chain_ends P hP m hm.2.2
  unfold cend; rw [dif_pos h]; exact h.choose_spec

theorem cend_eq_or : I.cend P m = m ∨ I.InQ P (I.cend P m) := by
  rcases Relation.ReflTransGen.cases_tail (chainEnd_cend hP hm).1 with e | ⟨c, _, hc⟩
  exacts [Or.inl e, Or.inr (I.nextC_some P _ _ hc).1]

/-- an agent with at most one good has no chain -/
theorem cend_one (h : (P m).card ≤ 1) : I.cend P m = m := by
  rcases Relation.ReflTransGen.cases_head (chainEnd_cend hP hm).1 with e | ⟨c, hc, _⟩
  · exact e.symm
  · have := I.nextC_some P m c hc
    have h2 := I.E_card P c this.1
    rw [this.2] at h2; omega

theorem cend_card : I.Free P (I.cend P m) ∧ (P (I.cend P m)).card ≤ 2 := by
  rcases cend_eq_or hP hm with e | e
  · rw [e]; exact ⟨hm.1, hm.2.1⟩
  · have := I.inQ_card P _ e
    exact ⟨I.free_of_card P _ (by omega), by omega⟩

/-- no agent of `Q` has the edge `B_{e(m)}` -/
theorem cend_last (q : A) (hq : I.InQ P q) : I.E P q ≠ P (I.cend P m) := fun e =>
  (I.nextC_none P _).1 (chainEnd_cend hP hm).2 ⟨q, hq, e⟩
end

theorem chain_desc (P : State A G) (m x : A) (h : Relation.ReflTransGen (fun x y => I.nextC P x = some y) m x) : I.Desc P m x := by
  induction h with
  | refl => exact .refl
  | tail _ h2 ih =>
    have := I.nextC_some P _ _ h2
    exact ih.tail ⟨this.1, this.2 ▸ subset_union_left⟩

theorem desc_cend (P : State A G) (hP : I.IsState P) (m : A) (hm : I.Host P m) : I.Desc P m (I.cend P m) :=
  I.chain_desc P m _ (chainEnd_cend hP hm).1

/-! ### Edges and free agents -/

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

/-- the edges of an agent of `U` with two goods -/
theorem inU_edge (P : State A G) (u : A) (h : I.InU P u) (T : Finset G) (hE : I.IsEdge u (P u) T) (h2 : 2 ≤ T.card) :
    I.Soft P u ∧ T = I.K u := by
  by_contra hc
  rw [((I.inU_facts P u h).2.2.2.2 T).1 ⟨hE, hc⟩] at h2; simp at h2

/-! ### Optimal pairs -/

theorem csys_none (P : State A G) : I.CSys P fun _ => none := ⟨by simp, by simp⟩

theorem optimal_exists : ∃ (P : State A G) (C : A → Option A), I.Optimal P C := by
  classical
  let X := {p : State A G × (A → Option A) // I.Regular p.1 ∧ I.CSys p.1 p.2}
  let r : X → X → Prop := fun p q => I.KeyLt q.1.1 q.1.2 p.1.1 p.1.2
  have : Std.Irrefl r := ⟨fun p h => by simp only [r, KeyLt] at h; omega⟩
  have : IsTrans X r := ⟨fun p q s h h' => by simp only [r, KeyLt] at h h' ⊢; omega⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨P, hP⟩ := I.regular_exists
  obtain ⟨m, _, hm⟩ := wf.has_min Set.univ ⟨⟨(P, fun _ => none), hP, I.csys_none P⟩, trivial⟩
  exact ⟨m.1.1, m.1.2, m.2.1, m.2.2, fun P' C' h h' hb => hm ⟨(P', C'), h, h'⟩ trivial hb⟩

theorem Optimal.maximal {P : State A G} {C : A → Option A} (h : I.Optimal P C) : I.Maximal P :=
  ⟨h.reg, fun P' h' => not_lt.1 fun hb => h.max P' _ h' (I.csys_none P') (Or.inl hb)⟩

end Core
end EFX.K4
