import Lean4k.S3.L3_1
import Lean4k.S3.L3_2
/-! # Section 3: TT* is not empty, optimal pairs exist, z_t -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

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

theorem tt_nonempty : ∃ P : State A G, I.TT P := by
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

theorem csys_none (P : State A G) : I.CSys P fun _ => none := ⟨by simp, by simp⟩

theorem optimal_exists : ∃ (P : State A G) (C : A → Option A), I.Optimal P C := by
  classical
  let X := {p : State A G × (A → Option A) // I.TT p.1 ∧ I.CSys p.1 p.2}
  let r : X → X → Prop := fun p q => I.Better q.1.1 q.1.2 p.1.1 p.1.2
  have : Std.Irrefl r := ⟨fun p h => by simp only [r, Better, Better2] at h; omega⟩
  have : IsTrans X r := ⟨fun p q s h h' => by simp only [r, Better, Better2] at h h' ⊢; omega⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨P, hP⟩ := I.tt_nonempty
  obtain ⟨m, _, hm⟩ := wf.has_min Set.univ ⟨⟨(P, fun _ => none), hP, I.csys_none P⟩, trivial⟩
  exact ⟨m.1.1, m.1.2, m.2.1, m.2.2, fun P' C' h h' hb => hm ⟨(P', C'), h, h'⟩ trivial hb⟩

theorem Optimal.max2 {P : State A G} {C : A → Option A} (h : I.Optimal P C) : I.Max2 P :=
  ⟨h.tt, fun P' h' hb => h.max P' _ h' (I.csys_none P') (Or.inl hb)⟩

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
theorem zt_facts (P : State A G) (hP : I.TT P) (t : G) (h : I.LowT P t) :
    ∃ z, I.Zt P z ∧ I.a z = t ∧ I.Frozen P z ∧ (∀ g, ¬ I.IsEdge z (P z) {g}) ∧ ∀ y, t ∈ P y → y = z := by
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨z, hz, ha⟩ := hP.top i hi
  refine ⟨z, hz, ha, ⟨I.a z, hz.2, i, by rw [ha]; exact I.need_a i _ hi.2⟩, fun g => by rw [hz.2]; exact I.no_need_a z g, fun y hy => ?_⟩
  exact I.unique_holder P hP.valid.toIsState hy (by rw [hz.2, ha]; exact mem_singleton_self _)

end Core
end EFX.K4
