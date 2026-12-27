import Lean4k.States.Edges
/-! # States: the scale φ -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem val_single (i : A) (g : G) : I.val i {g} = I.v i g := sum_singleton _ _
theorem val_pair (i : A) {x y : G} (h : x ≠ y) : I.val i {x, y} = I.v i x + I.v i y := sum_pair h
theorem val_K (i : A) (h4 : ¬ I.Rank3 i) : I.val i (I.K i) = I.v i (I.c i) + I.v i (I.d i) := I.val_pair i (fun h => h4 h.symm)

/-- no admissible base of a locked agent lies between b+d and a+d, except {a,d} -/
theorem gap_locked (i : A) (hL : I.Locked i) (B : Finset G) (ha : I.Adm i B) (h1 : I.v i (I.b i) + I.v i (I.d i) < I.val i B) :
    I.v i (I.a i) + I.v i (I.d i) ≤ I.val i B := by
  have hB := I.adm_sub i ha
  have h4 := hL.1
  have hL' := hL.2
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  have hs := I.safe_iff i hB
  rw [I.val4 i h4 hB, I.val4 i h4 (subset_refl _)] at hs
  rcases ha with rfl | ⟨g, hg, rfl⟩ | h | h | h | h
  · simp [val] at h1
  · rw [val_single] at h1
    rcases (I.mem_R i g).1 hg with rfl | rfl | rfl | rfl <;> omega
  · have h := hs.1 h.2
    rw [I.val4 i h4 hB] at h1 ⊢
    clear hs
    by_cases ka : I.a i ∈ B <;> by_cases kb : I.b i ∈ B <;> by_cases kc : I.c i ∈ B <;> by_cases kd : I.d i ∈ B <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ka, kb, kc, kd] at h h1 ⊢ <;> omega
  · rw [I.subT3_iff i hB, I.card4 i h4 hB, I.val4 i h4 hB] at h
    rw [I.val4 i h4 hB] at h1 ⊢
    clear hs
    by_cases ka : I.a i ∈ B <;> by_cases kb : I.b i ∈ B <;> by_cases kc : I.c i ∈ B <;> by_cases kd : I.d i ∈ B <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ka, kb, kc, kd] at h h1 ⊢ <;> omega
  · rw [h.2, I.val_K i h4] at h1; omega
  · rw [h.2, I.val_pair i n3]

/-- the admissible bases of a mild agent worth at least b and less than a are {b} and {c,d} -/
theorem gap_mild (i : A) (hm : I.Mild i) (B : Finset G) (ha : I.Adm i B) (h1 : I.v i (I.b i) ≤ I.val i B)
    (h2 : I.val i B < I.v i (I.a i)) : B = {I.b i} ∨ B = I.K i := by
  have hB := I.adm_sub i ha
  have h4 := hm.1
  have hm' := hm.2
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  rcases ha with rfl | ⟨g, hg, rfl⟩ | h | h | h | h
  · simp [val] at h1; omega
  · rw [val_single] at h1 h2
    rcases (I.mem_R i g).1 hg with rfl | rfl | rfl | rfl
    · omega
    · exact Or.inl rfl
    · omega
    · omega
  · have h := (I.safe_iff i hB).1 h.2
    rw [I.val4 i h4 (subset_refl _)] at h
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or] at h
    omega
  · omega
  · exact Or.inr h.2
  · rw [h.2, I.val_pair i n3] at h2; omega

/-- π = v except for the base {a,d} of a locked agent -/
theorem piv_eq (i : A) (B : Finset G) (h : ¬ (I.Locked i ∧ B = {I.a i, I.d i})) : I.piv i B = I.val i B := by
  unfold piv; rw [if_neg h]

theorem piv_ad (i : A) (B : Finset G) (h : I.Locked i ∧ B = {I.a i, I.d i}) :
    I.piv i B = I.v i (I.b i) + I.v i (I.d i) ∧ I.val i B = I.v i (I.a i) + I.v i (I.d i) := by
  refine ⟨by unfold piv; rw [if_pos h], ?_⟩
  rw [h.2, I.val_pair i (I.ne_ad i)]

theorem piv_low (i : A) (B : Finset G) : I.piv i B ≤ I.val i B := by
  by_cases h : I.Locked i ∧ B = {I.a i, I.d i}
  · have := I.piv_ad i B h; have := I.hab i; omega
  · exact (I.piv_eq i B h).le

/-- comparison with a: `π` and `v` agree -/
theorem piv_a (i : A) (B : Finset G) : I.piv i B < I.v i (I.a i) ↔ I.val i B < I.v i (I.a i) := by
  by_cases h : I.Locked i ∧ B = {I.a i, I.d i}
  · have := I.piv_ad i B h; have := h.1.2; omega
  · rw [I.piv_eq i B h]; omega

theorem val_lt_of_piv (i : A) (B B' : Finset G) (h : I.Adm i B) (h' : I.Adm i B') (hlt : I.piv i B < I.piv i B') :
    I.val i B < I.val i B' := by
  by_cases h1 : I.Locked i ∧ B = {I.a i, I.d i}
  · have e := I.piv_ad i B h1
    have h2 := I.piv_low i B'
    have h3 := I.gap_locked i h1.1 B' h' (by omega)
    by_contra hcon
    have he : I.val i B = I.val i B' := by omega
    have := I.inj i B B' (I.adm_sub i h) (I.adm_sub i h') he
    subst this; omega
  · have := I.piv_eq i B h1; have := I.piv_low i B'; omega

theorem bK0 (i : A) (hm : I.Mild i) (B : Finset G) (h : B = {I.b i} ∨ B = I.K i) :
    I.phi0 i B = 0 ∧ I.piv i B = I.val i B ∧ I.v i (I.b i) ≤ I.val i B ∧ I.val i B < I.v i (I.a i) := by
  have h4 := hm.1
  have hm' := hm.2
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  have hv : I.v i (I.b i) ≤ I.val i B ∧ I.val i B < I.v i (I.a i) := by
    rcases h with rfl | rfl
    · rw [val_single]; omega
    · rw [I.val_K i h4]; omega
  refine ⟨by unfold phi0; rw [if_pos hm, if_pos h], I.piv_eq i B ?_, hv⟩
  rintro ⟨_, e⟩
  rw [e, I.val_pair i n3] at hv; omega

theorem phi_tier0 (i : A) (hm : I.Mild i) (B : Finset G) (h : ¬ (B = {I.b i} ∨ B = I.K i)) :
    (I.val i B < I.v i (I.a i) ∧ I.phi0 i B = I.piv i B - I.v i (I.a i) ∧ I.phi0 i B < 0) ∨
    (I.v i (I.a i) ≤ I.val i B ∧ I.phi0 i B = I.piv i B - I.v i (I.a i) + 1 ∧ 1 ≤ I.phi0 i B) := by
  have ha := I.piv_a i B
  by_cases hlt : I.piv i B < I.v i (I.a i)
  · refine Or.inl ⟨ha.1 hlt, ?_⟩
    have : I.phi0 i B = I.piv i B - I.v i (I.a i) := by unfold phi0; rw [if_pos hm, if_neg h, if_pos hlt]
    exact ⟨this, by omega⟩
  · refine Or.inr ⟨by have := not_congr ha; omega, ?_⟩
    have : I.phi0 i B = I.piv i B - I.v i (I.a i) + 1 := by unfold phi0; rw [if_pos hm, if_neg h, if_neg hlt]
    exact ⟨this, by omega⟩

/-- φ is strictly increasing in π, with one exception -/
theorem phi_strict0 (i : A) (B B' : Finset G) (h : I.Adm i B) (h' : I.Adm i B') (hlt : I.piv i B < I.piv i B')
    (hx : ¬ (I.Mild i ∧ (B = {I.b i} ∨ B = I.K i) ∧ (B' = {I.b i} ∨ B' = I.K i))) : I.phi0 i B < I.phi0 i B' := by
  by_cases hm : I.Mild i
  swap
  · unfold phi0; rw [if_neg hm, if_neg hm]; exact hlt
  have hv := I.val_lt_of_piv i B B' h h' hlt
  by_cases h1 : B = {I.b i} ∨ B = I.K i
  · by_cases h2 : B' = {I.b i} ∨ B' = I.K i
    · exact absurd ⟨hm, h1, h2⟩ hx
    · have e := I.bK0 i hm B h1
      rcases I.phi_tier0 i hm B' h2 with t | t
      · exact absurd (I.gap_mild i hm B' h' (by omega) t.1) h2
      · omega
  · rcases I.phi_tier0 i hm B h1 with t | t
    · by_cases h2 : B' = {I.b i} ∨ B' = I.K i
      · have e := I.bK0 i hm B' h2; omega
      · rcases I.phi_tier0 i hm B' h2 with t' | t' <;> omega
    · have h2 : ¬ (B' = {I.b i} ∨ B' = I.K i) := fun h2 => by have e := I.bK0 i hm B' h2; omega
      rcases I.phi_tier0 i hm B' h2 with t' | t' <;> omega

theorem phi_eq_of_piv0 (i : A) (B B' : Finset G) (h : I.Adm i B) (h' : I.Adm i B') (he : I.piv i B = I.piv i B') :
    I.phi0 i B = I.phi0 i B' := by
  by_cases hm : I.Mild i
  swap
  · unfold phi0; rw [if_neg hm, if_neg hm]; exact he
  have key : ∀ C C' : Finset G, I.Adm i C' → I.piv i C = I.piv i C' → (C = {I.b i} ∨ C = I.K i) → (C' = {I.b i} ∨ C' = I.K i) := by
    intro C C' hC' he hC
    have e := I.bK0 i hm C hC
    have := I.piv_low i C'
    exact I.gap_mild i hm C' hC' (by omega) ((I.piv_a i C').1 (by omega))
  by_cases h1 : B = {I.b i} ∨ B = I.K i
  · rw [(I.bK0 i hm B h1).1, (I.bK0 i hm B' (key B B' h' he h1)).1]
  · have h2 : ¬ (B' = {I.b i} ∨ B' = I.K i) := fun h2 => h1 (key B' B h he.symm h2)
    have a1 := I.piv_a i B
    have a2 := I.piv_a i B'
    rcases I.phi_tier0 i hm B h1 with t | t <;> rcases I.phi_tier0 i hm B' h2 with t' | t' <;> omega

/-- the values of the raw scale for a mild agent -/
theorem phi_mild0 (i : A) (hm : I.Mild i) : I.phi0 i {I.a i} = 1 ∧ I.phi0 i {I.b i} = 0 ∧ I.phi0 i (I.K i) = 0 := by
  have h4 := hm.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  refine ⟨?_, (I.bK0 i hm _ (Or.inl rfl)).1, (I.bK0 i hm _ (Or.inr rfl)).1⟩
  have hne : ¬ (({I.a i} : Finset G) = {I.b i} ∨ ({I.a i} : Finset G) = I.K i) := by
    intro h
    have := (I.bK0 i hm _ h).2.2.2
    rw [val_single] at this; omega
  have e : I.piv i {I.a i} = I.val i {I.a i} := I.piv_eq i _ (by
    rintro ⟨_, e⟩
    have := congrArg card e
    rw [card_pair n3] at this; simp at this)
  rw [val_single] at e
  rcases I.phi_tier0 i hm _ hne with t | t
  · rw [val_single] at t; omega
  · omega

theorem phi_low0 (i : A) (hm : I.Mild i) (B : Finset G) (h : I.Adm i B) :
    (I.val i B < I.v i (I.a i) ↔ I.phi0 i B ≤ 0) ∧ (I.phi0 i B = 0 → B = {I.b i} ∨ B = I.K i) ∧ (I.phi0 i B = 1 → B = {I.a i}) := by
  by_cases h1 : B = {I.b i} ∨ B = I.K i
  · have e := I.bK0 i hm B h1
    exact ⟨by omega, fun _ => h1, by omega⟩
  · rcases I.phi_tier0 i hm B h1 with t | t
    · exact ⟨by omega, by omega, by omega⟩
    · refine ⟨by omega, by omega, fun h0 => ?_⟩
      have hp : I.piv i B = I.v i (I.a i) := by omega
      by_cases hL : I.Locked i ∧ B = {I.a i, I.d i}
      · have := I.piv_ad i B hL; have := hL.1.2; omega
      · have e := I.piv_eq i B hL
        refine I.inj i B _ (I.adm_sub i h) (I.sub1 i (I.aR i)) ?_
        have e2 := I.val_single i (I.a i)
        have : I.val i B = I.val i {I.a i} := by omega
        exact this

/-! ### the bounded scale -/

theorem mem_levels (i : A) (B : Finset G) (h : I.Adm i B) : I.phi0 i B ∈ I.levels i := by
  classical
  exact mem_image.2 ⟨B, mem_filter.2 ⟨mem_powerset.2 (I.adm_sub i h), h⟩, rfl⟩

theorem levels_card (i : A) : (I.levels i).card ≤ 16 := by
  classical
  refine card_image_le.trans ((card_filter_le _ _).trans ?_)
  rw [card_powerset]
  have : (I.R i).card ≤ 4 := card_le_four
  calc 2 ^ (I.R i).card ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) this
    _ = 16 := by norm_num

theorem cnt_mono (S : Finset ℤ) {x y : ℤ} (h : x ≤ y) : (S.filter (· < x)).card ≤ (S.filter (· < y)).card :=
  card_le_card fun z hz => by rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans_le h⟩

theorem cnt_lt (S : Finset ℤ) {x y : ℤ} (hx : x ∈ S) (h : x < y) : (S.filter (· < x)).card < (S.filter (· < y)).card :=
  card_lt_card ⟨fun z hz => by rw [mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans h⟩,
    fun hs => absurd (mem_filter.1 (hs (mem_filter.2 ⟨hx, h⟩))).2 (lt_irrefl _)⟩

/-- the scale takes at most 16 consecutive values, from `-low0 i` on -/
theorem phi_range (i : A) (B : Finset G) (h : I.Adm i B) : -I.low0 i ≤ I.phi i B ∧ I.phi i B ≤ -I.low0 i + 15 := by
  have h1 := I.levels_card i
  have h2 : ((I.levels i).filter (· < I.phi0 i B)).card < (I.levels i).card :=
    card_lt_card ⟨filter_subset _ _, fun hs => absurd (mem_filter.1 (hs (I.mem_levels i B h))).2 (lt_irrefl _)⟩
  unfold phi; omega

theorem phi_lt_iff (i : A) (B B' : Finset G) (h : I.Adm i B) (_h' : I.Adm i B') : I.phi i B < I.phi i B' ↔ I.phi0 i B < I.phi0 i B' := by
  unfold phi
  constructor
  · intro hl; by_contra hc
    have := cnt_mono (I.levels i) (not_lt.1 hc); omega
  · intro hl; have := cnt_lt (I.levels i) (I.mem_levels i B h) hl; omega

theorem adm_b (i : A) : I.Adm i {I.b i} := Or.inr (Or.inl ⟨_, I.bR i, rfl⟩)
theorem adm_a (i : A) : I.Adm i {I.a i} := Or.inr (Or.inl ⟨_, I.aR i, rfl⟩)

theorem bK (i : A) (hm : I.Mild i) (B : Finset G) (h : B = {I.b i} ∨ B = I.K i) :
    I.phi i B = 0 ∧ I.piv i B = I.val i B ∧ I.v i (I.b i) ≤ I.val i B ∧ I.val i B < I.v i (I.a i) := by
  have h0 := I.bK0 i hm B h
  refine ⟨?_, h0.2⟩
  unfold phi low0; rw [h0.1, if_pos hm]; omega

theorem phi_strict (i : A) (B B' : Finset G) (h : I.Adm i B) (h' : I.Adm i B') (hlt : I.piv i B < I.piv i B')
    (hx : ¬ (I.Mild i ∧ (B = {I.b i} ∨ B = I.K i) ∧ (B' = {I.b i} ∨ B' = I.K i))) : I.phi i B < I.phi i B' :=
  (I.phi_lt_iff i B B' h h').2 (I.phi_strict0 i B B' h h' hlt hx)

theorem phi_eq_of_piv (i : A) (B B' : Finset G) (h : I.Adm i B) (h' : I.Adm i B') (he : I.piv i B = I.piv i B') :
    I.phi i B = I.phi i B' := by unfold phi; rw [I.phi_eq_of_piv0 i B B' h h' he]

/-- the values of `φ` for a mild agent that the counting uses -/
theorem phi_mild (i : A) (hm : I.Mild i) : I.phi i {I.a i} = 1 ∧ I.phi i {I.b i} = 0 ∧ I.phi i (I.K i) = 0 := by
  refine ⟨?_, (I.bK i hm _ (Or.inl rfl)).1, (I.bK i hm _ (Or.inr rfl)).1⟩
  have h0 := I.phi_mild0 i hm
  have hb := I.mem_levels i _ (I.adm_b i)
  rw [h0.2.1] at hb
  have h1 := cnt_lt (I.levels i) hb (show (0:ℤ) < 1 by norm_num)
  have h2 : ((I.levels i).filter (· < 1)).card ≤ ((I.levels i).filter (· < 0)).card + 1 := by
    refine le_trans (card_le_card fun z hz => ?_) (card_insert_le 0 _)
    rw [mem_filter] at hz
    rw [mem_insert, mem_filter]
    by_cases hz0 : z = 0
    · exact Or.inl hz0
    · exact Or.inr ⟨hz.1, by omega⟩
  unfold phi low0; rw [h0.1, if_pos hm]; omega

theorem phi_low (i : A) (hm : I.Mild i) (B : Finset G) (h : I.Adm i B) :
    (I.val i B < I.v i (I.a i) ↔ I.phi i B ≤ 0) ∧ (I.phi i B = 0 → B = {I.b i} ∨ B = I.K i) ∧ (I.phi i B = 1 → B = {I.a i}) := by
  have h0 := I.phi_low0 i hm B h
  have e := I.phi_mild i hm
  have e0 := I.phi_mild0 i hm
  have b1 := I.phi_lt_iff i B _ h (I.adm_b i)
  have b2 := I.phi_lt_iff i _ B (I.adm_b i) h
  have a1 := I.phi_lt_iff i B _ h (I.adm_a i)
  have a2 := I.phi_lt_iff i _ B (I.adm_a i) h
  rw [e.2.1, e0.2.1] at b1 b2
  rw [e.1, e0.1] at a1 a2
  exact ⟨h0.1.trans (by omega), fun hz => h0.2.1 (by omega), fun hz => h0.2.2 (by omega)⟩

/-- the base {a,d} of a locked agent is never an edge -/
theorem edge_ne_ad (i : A) (B T : Finset G) (h : I.Adm i B) (hT : I.IsEdge i B T) : ¬ (I.Locked i ∧ T = {I.a i, I.d i}) := by
  rintro ⟨hL, e⟩
  have h4 := hL.1
  have hL' := hL.2
  have hTR := I.edge_sub i hT
  have hB := I.adm_sub i h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  rw [I.edge_mem i hTR, I.val4 i h4 hTR, I.val4 i h4 hB, e] at hT
  have hs := fun hs : I.Safe i B => I.no_edge_safe i B T hs (by rw [I.edge_mem i hTR, I.val4 i h4 hTR, I.val4 i h4 hB, e]; exact hT)
  rw [I.safe_iff i hB, I.val4 i h4 hB, I.val4 i h4 (subset_refl _)] at hs
  by_cases ka : I.a i ∈ B <;> by_cases kb : I.b i ∈ B <;> by_cases kc : I.c i ∈ B <;> by_cases kd : I.d i ∈ B <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ka, kb, kc, kd] at hT hs <;> omega

/-- **(P2)** -/
theorem P2 (i : A) (B T : Finset G) (h : I.Adm i B) (hT : I.IsEdge i B T) (hk : ¬ I.KEdge i B T) :
    I.phi i B < I.phi i T := by
  have hTa := I.edge_adm i B T h hT
  have e := I.piv_eq i T (I.edge_ne_ad i B T h hT)
  have hv := hT.2.1
  have hl := I.piv_low i B
  refine I.phi_strict i B T h hTa (by omega) ?_
  rintro ⟨hm, h1, h2⟩
  have h4 := hm.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  have hm' := hm.2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [h1, h2] at hv; omega
  · exact hk ⟨hm, h1, h2⟩
  · rw [h1, h2, val_single, I.val_K i h4] at hv; omega
  · rw [h1, h2] at hv; omega

theorem P2K (i : A) (B T : Finset G) (hk : I.KEdge i B T) : I.phi i T = I.phi i B := by
  rw [(I.bK i hk.1 T (Or.inr hk.2.2)).1, (I.bK i hk.1 B (Or.inl hk.2.1)).1]

/-- the two cases in which φ does not fall but the value does -/
theorem phi_exc (i : A) (B B' : Finset G) (h : I.Adm i B) (h' : I.Adm i B') (hle : I.phi i B ≤ I.phi i B') (hv : I.val i B' < I.val i B) :
    (I.Mild i ∧ B = I.K i ∧ B' = {I.b i}) ∨ (I.Locked i ∧ B = {I.a i, I.d i} ∧ B' = {I.b i, I.d i}) := by
  have hge : I.piv i B' ≤ I.piv i B := by
    by_contra hc
    have := I.val_lt_of_piv i B B' h h' (by omega); omega
  by_cases hx : I.Mild i ∧ (B' = {I.b i} ∨ B' = I.K i) ∧ (B = {I.b i} ∨ B = I.K i)
  · obtain ⟨hm, h1, h2⟩ := hx
    have h4 := hm.1
    have hm' := hm.2
    left
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · rw [h1, h2] at hv; omega
    · exact ⟨hm, h2, h1⟩
    · rw [h1, h2, val_single, I.val_K i h4] at hv; omega
    · rw [h1, h2] at hv; omega
  · right
    have he : I.piv i B' = I.piv i B := by
      by_contra hc
      have := I.phi_strict i B' B h' h (by omega) hx; omega
    by_cases hL : I.Locked i ∧ B = {I.a i, I.d i}
    · refine ⟨hL.1, hL.2, ?_⟩
      have e := I.piv_ad i B hL
      have hne : ¬ (I.Locked i ∧ B' = {I.a i, I.d i}) := fun h2 => by rw [h2.2, hL.2] at hv; omega
      have e' := I.piv_eq i B' hne
      refine I.inj i B' _ (I.adm_sub i h') (I.sub2 i (I.bR i) (I.dR i)) ?_
      have e2 := I.val_pair i (I.ne_bd i)
      have : I.val i B' = I.val i {I.b i, I.d i} := by omega
      exact this
    · have := I.piv_eq i B hL; have := I.piv_low i B'; omega

/-- at the base {b,d} of a locked agent the only possible edge is {a,c} -/
theorem edge_bd (i : A) (hL : I.Locked i) (T : Finset G) (h : I.IsEdge i {I.b i, I.d i} T) : I.a i ∈ T ∧ 2 ≤ T.card := by
  have hs : ¬ I.Safe i {I.b i, I.d i} := fun hs => I.no_edge_safe i _ T hs h
  have ht : I.Tab i {I.b i, I.d i} := ⟨hL.1, hs, Or.inr (Or.inl ⟨hL, rfl⟩)⟩
  have hf := I.tab_facts i _ ht
  rw [I.tab_edge i _ T ht] at h
  subst h
  exact ⟨by simp [aR, I.ne_ab, I.ne_ad], hf.2.2.2.1.ge⟩

/-- **(P3)** for needs -/
theorem P3need (i : A) (B B' : Finset G) (h : I.Adm i B) (h' : I.Adm i B') (hle : I.phi i B ≤ I.phi i B') (g : G)
    (hg : I.IsEdge i B' {g}) : I.IsEdge i B {g} := by
  by_cases hv : I.val i B ≤ I.val i B'
  · have h1 := hg.2.1
    rw [val_single] at h1
    rw [isEdge_iff]
    refine ⟨I.edge_sub i hg, ?_, by rw [val_single]; omega, ?_⟩
    · intro x hx hxB
      rw [mem_singleton] at hx; subst hx
      have := I.val_mono i (singleton_subset_iff.2 hxB)
      rw [val_single] at this; omega
    · intro x hx
      rw [mem_singleton] at hx; subst hx
      rw [val_single]; omega
  · rcases I.phi_exc i B B' h h' hle (by omega) with ⟨hm, rfl, rfl⟩ | ⟨hL, rfl, rfl⟩
    · rcases (I.edge_b i hm.1 _).1 hg with e | ⟨e, _⟩
      · rw [e]; exact (I.edge_lazy i hm _).2 rfl
      · have : ({g} : Finset G).card = 2 := by rw [e]; exact card_pair (fun e => hm.1 e.symm)
        simp at this
    · have := (I.edge_bd i hL _ hg).2
      simp at this

/-- **(P3)** for edges -/
theorem P3edge (i : A) (B B' : Finset G) (h : I.Adm i B) (h' : I.Adm i B') (hle : I.phi i B ≤ I.phi i B') (T : Finset G)
    (hT : I.IsEdge i B' T) (hd : Disjoint T B) : ∃ T' ⊆ T, I.IsEdge i B T' := by
  by_cases hv : I.val i B ≤ I.val i B'
  · exact I.exists_edge i B T hd (by have := hT.2.1; omega)
  · rcases I.phi_exc i B B' h h' hle (by omega) with ⟨hm, rfl, rfl⟩ | ⟨hL, rfl, rfl⟩
    · rcases (I.edge_b i hm.1 _).1 hT with e | ⟨e, _⟩
      · exact ⟨T, subset_refl _, (I.edge_lazy i hm _).2 e⟩
      · rw [e, disjoint_self_iff_empty] at hd
        have : I.c i ∈ I.K i := by simp [K]
        rw [hd] at this; simp at this
    · have := (I.edge_bd i hL _ hT).1
      exact absurd (by simp) (disjoint_left.1 hd this)

/-- a safe set is above every live admissible base -/
theorem safe_gt (q : A) (B B' : Finset G) (h : I.Adm q B) (hl : ¬ I.Safe q B) (h' : B' ⊆ I.R q) (hs : I.Safe q B') :
    I.Adm q B' ∧ I.phi q B < I.phi q B' := by
  have ha' : I.Adm q B' := Or.inr (Or.inr (Or.inl ⟨h', hs⟩))
  have h1 := (not_congr (I.safe_iff q (I.adm_sub q h))).1 hl
  have h2 := (I.safe_iff q h').1 hs
  have hp := I.piv_low q B
  have hp' : I.piv q B' = I.val q B' := by
    refine I.piv_eq q B' ?_
    rintro ⟨hL, e⟩
    have h4 := hL.1
    have hL' := hL.2
    have hc := I.nes4 q h4
    rw [I.val4 q h4 (subset_refl _), e, I.val_pair q hc.2.2.1] at h2
    simp only [aR, bR, cR, dR, if_true] at h2
    omega
  refine ⟨ha', I.phi_strict q B B' h ha' (by omega) ?_⟩
  rintro ⟨hm, _, e⟩
  have hb := I.bK q hm B' e
  have h4 := hm.1
  have N := I.num4 q h4
  rw [I.val4 q h4 (subset_refl _)] at h2
  simp only [aR, bR, cR, dR, if_true] at h2
  have : I.val q B' ≤ I.v q (I.c q) + I.v q (I.d q) := by
    rcases e with e | e
    · rw [e, val_single]; have := hm.2; omega
    · rw [e, I.val_K q h4]
  omega

end Core
end EFX.K4
