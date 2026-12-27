import Lean4k.States.Sets
/-! # States: the edges at the admissible bases -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- at ∅, {c}, {d}, and for rank 3 at {b}, all edges are single goods -/
theorem edge_low (i : A) (B T : Finset G) (hB : B = ∅ ∨ B = {I.c i} ∨ B = {I.d i} ∨ (I.Rank3 i ∧ B = {I.b i}))
    (h : I.IsEdge i B T) : T.card = 1 := by
  have hT := I.edge_sub i h
  rw [I.edge_mem i hT] at h
  by_cases h4 : I.Rank3 i
  · have h3 := h4
    have h3' : I.d i = I.c i := h3
    have n1 := I.ne_ab i; have n2 := I.ne_ac i; have n3 := I.ne_bc i; have n4 := n1.symm; have n5 := n2.symm; have n6 := n3.symm
    have N := I.num3 i h3
    have hBR : B ⊆ I.R i := by
      rcases hB with rfl | rfl | rfl | ⟨_, rfl⟩
      exacts [empty_subset _, I.sub1 i (I.cR i), I.sub1 i (I.dR i), I.sub1 i (I.bR i)]
    rw [I.val3 i h3 hT, I.val3 i h3 hBR] at h
    rw [I.card3 i h3 hT]
    rcases hB with rfl | rfl | rfl | ⟨_, rfl⟩ <;> by_cases ha : I.a i ∈ T <;> by_cases hb : I.b i ∈ T <;> by_cases hc : I.c i ∈ T <;>
      simp only [n1, n2, n3, n4, n5, n6, h3', mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ha, hb, hc] at h ⊢ <;> omega
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
    have N := I.num4 i h4
    have hBR : B ⊆ I.R i := by
      rcases hB with rfl | rfl | rfl | ⟨_, rfl⟩
      exacts [empty_subset _, I.sub1 i (I.cR i), I.sub1 i (I.dR i), I.sub1 i (I.bR i)]
    rw [I.val4 i h4 hT, I.val4 i h4 hBR] at h
    rw [I.card4 i h4 hT]
    rcases hB with rfl | rfl | rfl | ⟨h', rfl⟩
    pick_goal 4
    · exact absurd h' h4
    all_goals
      by_cases ha : I.a i ∈ T <;> by_cases hb : I.b i ∈ T <;> by_cases hc : I.c i ∈ T <;> by_cases hd : I.d i ∈ T <;>
      simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ha, hb, hc, hd] at h ⊢ <;> omega

/-- at {b}, with four goods -/
theorem edge_b (i : A) (h4 : ¬ I.Rank3 i) (T : Finset G) :
    I.IsEdge i {I.b i} T ↔ T = {I.a i} ∨ (T = I.K i ∧ I.v i (I.b i) < I.v i (I.c i) + I.v i (I.d i)) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  by_cases hT : T ⊆ I.R i
  swap
  · exact ⟨fun h => absurd (I.edge_sub i h) hT, by
      rintro (rfl | ⟨rfl, _⟩)
      exacts [absurd (I.sub1 i (I.aR i)) hT, absurd (I.K_sub i) hT]⟩
  rw [I.edge_mem i hT, I.val4 i h4 hT, I.val4 i h4 (I.sub1 i (I.bR i)), I.eq4 i hT (I.sub1 i (I.aR i)), I.eq4 i hT (I.K_sub i)]
  by_cases ha : I.a i ∈ T <;> by_cases hb : I.b i ∈ T <;> by_cases hc : I.c i ∈ T <;> by_cases hd : I.d i ∈ T <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ha, hb, hc, hd] <;> omega

/-- at {a}: the pairs in {b,c,d} worth more than a -/
theorem edge_a (i : A) (hl : ¬ I.Light i) (h4 : ¬ I.Rank3 i) (T : Finset G) :
    I.IsEdge i {I.a i} T ↔ T ⊆ I.T3 i ∧ T.card = 2 ∧ I.v i (I.a i) < I.val i T := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  by_cases hT : T ⊆ I.R i
  swap
  · exact ⟨fun h => absurd (I.edge_sub i h) hT, fun h => absurd (h.1.trans (I.T3_sub i)) hT⟩
  rw [I.edge_mem i hT, I.val4 i h4 hT, I.val4 i h4 (I.sub1 i (I.aR i)), I.subT3_iff i hT, I.card4 i h4 hT]
  unfold Light at hl
  simp only [h4, not_false_eq_true, true_and, not_lt] at hl
  by_cases ha : I.a i ∈ T <;> by_cases hb : I.b i ∈ T <;> by_cases hc : I.c i ∈ T <;> by_cases hd : I.d i ∈ T <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ha, hb, hc, hd] <;> omega

/-- at {a}, light: only {b,c,d} -/
theorem edge_a_light (i : A) (hl : I.Light i) (T : Finset G) :
    I.IsEdge i {I.a i} T ↔ T = I.T3 i := by
  have h4 := hl.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  by_cases hT : T ⊆ I.R i
  swap
  · exact ⟨fun h => absurd (I.edge_sub i h) hT, by rintro rfl; exact absurd (I.T3_sub i) hT⟩
  rw [I.edge_mem i hT, I.val4 i h4 hT, I.val4 i h4 (I.sub1 i (I.aR i)), I.eq4 i hT (I.T3_sub i)]
  have hl' := hl.2
  by_cases ha : I.a i ∈ T <;> by_cases hb : I.b i ∈ T <;> by_cases hc : I.c i ∈ T <;> by_cases hd : I.d i ∈ T <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ha, hb, hc, hd] <;> omega

theorem safe_T3 (i : A) (hl : I.Light i) : I.Safe i (I.T3 i) := by
  have h4 := hl.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  rw [I.safe_iff i (I.T3_sub i), I.val4 i h4 (I.T3_sub i), I.val4 i h4 (subset_refl _)]
  simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or]
  omega

/-- at {a}, rank 3: only {b,c} -/
theorem edge_a_rank3 (i : A) (h3 : I.Rank3 i) (T : Finset G) :
    I.IsEdge i {I.a i} T ↔ T = {I.b i, I.c i} := by
  have h3' : I.d i = I.c i := h3
  have n1 := I.ne_ab i; have n2 := I.ne_ac i; have n3 := I.ne_bc i; have n4 := n1.symm; have n5 := n2.symm; have n6 := n3.symm
  have N := I.num3 i h3
  by_cases hT : T ⊆ I.R i
  swap
  · exact ⟨fun h => absurd (I.edge_sub i h) hT, by rintro rfl; exact absurd (I.sub2 i (I.bR i) (I.cR i)) hT⟩
  rw [I.edge_mem i hT, I.val3 i h3 hT, I.val3 i h3 (I.sub1 i (I.aR i)), I.eq4 i hT (I.sub2 i (I.bR i) (I.cR i))]
  by_cases ha : I.a i ∈ T <;> by_cases hb : I.b i ∈ T <;> by_cases hc : I.c i ∈ T <;>
    simp only [n1, n2, n3, n4, n5, n6, h3', mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ha, hb, hc] <;> omega

/-- at a lazy base: only {a} -/
theorem edge_lazy (i : A) (hm : I.Mild i) (T : Finset G) :
    I.IsEdge i (I.K i) T ↔ T = {I.a i} := by
  have h4 := hm.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  by_cases hT : T ⊆ I.R i
  swap
  · exact ⟨fun h => absurd (I.edge_sub i h) hT, by rintro rfl; exact absurd (I.sub1 i (I.aR i)) hT⟩
  rw [I.edge_mem i hT, I.val4 i h4 hT, I.val4 i h4 (I.K_sub i), I.eq4 i hT (I.sub1 i (I.aR i))]
  have hm' := hm.2
  by_cases ha : I.a i ∈ T <;> by_cases hb : I.b i ∈ T <;> by_cases hc : I.c i ∈ T <;> by_cases hd : I.d i ∈ T <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ha, hb, hc, hd] <;> omega

/-- every other live admissible base with two or more goods is in the table -/
theorem tab_of_live (i : A) (B : Finset G) (ha : I.Adm i B) (h2 : 2 ≤ B.card) (hl : ¬ I.Safe i B)
    (hk : ¬ (I.Mild i ∧ B = I.K i)) : I.Tab i B := by
  have hB := I.adm_sub i ha
  by_cases h4 : I.Rank3 i
  · exfalso
    have h3 := h4
    have h3' : I.d i = I.c i := h3
    have n1 := I.ne_ab i; have n2 := I.ne_ac i; have n3 := I.ne_bc i; have n4 := n1.symm; have n5 := n2.symm; have n6 := n3.symm
    have N := I.num3 i h3
    rw [I.safe_iff i hB, I.val3 i h3 hB, I.val3 i h3 (subset_refl _)] at hl
    rcases ha with rfl | ⟨g, hg, rfl⟩ | h | h | ⟨h, _⟩ | ⟨h, _⟩
    · simp at h2
    · simp at h2
    · rw [I.safe_iff i hB, I.val3 i h3 hB, I.val3 i h3 (subset_refl _)] at h; omega
    · rw [I.subT3_iff i hB, I.card3 i h3 hB, I.val3 i h3 hB] at h
      by_cases ka : I.a i ∈ B <;> by_cases kb : I.b i ∈ B <;> by_cases kc : I.c i ∈ B <;>
      simp only [n1, n2, n3, n4, n5, n6, h3', mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ka, kb, kc] at h hl <;> omega
    · exact h.1 h3
    · exact h.1 h3
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  refine ⟨h4, hl, ?_⟩
  rcases ha with rfl | ⟨g, hg, rfl⟩ | h | h | h | h
  · simp at h2
  · simp at h2
  · exact absurd h.2 hl
  · by_cases hL : I.Locked i
    · have hL' := hL.2
      rw [I.safe_iff i hB, I.val4 i h4 hB, I.val4 i h4 (subset_refl _)] at hl
      rw [I.eq4 i hB (I.sub2 i (I.bR i) (I.dR i)), I.eq4 i hB (I.sub2 i (I.cR i) (I.dR i)), I.eq4 i hB (I.sub2 i (I.aR i) (I.dR i))]
      rw [I.subT3_iff i hB, I.card4 i h4 hB, I.val4 i h4 hB] at h
      by_cases ka : I.a i ∈ B <;> by_cases kb : I.b i ∈ B <;> by_cases kc : I.c i ∈ B <;> by_cases kd : I.d i ∈ B <;>
      simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ka, kb, kc, kd, hL] at h hl ⊢ <;> omega
    · exact Or.inl ⟨hL, h⟩
  · exact absurd h hk
  · exact Or.inr (Or.inr (Or.inr h))

theorem tab_sub (i : A) (B : Finset G) (h : I.Tab i B) : B ⊆ I.R i := by
  rcases h.2.2 with h | h | h | h
  exacts [h.2.1.trans (I.T3_sub i), h.2 ▸ I.sub2 i (I.bR i) (I.dR i), h.2.1 ▸ I.sub2 i (I.cR i) (I.dR i), h.2 ▸ I.sub2 i (I.aR i) (I.dR i)]

/-- the table in terms of memberships and values: `B` has two goods, no single other good is worth more, and `R ∖ B` is absolutely safe -/
theorem tab_num (i : A) (B : Finset G) (h : I.Tab i B) :
    B.card = 2 ∧ (I.a i ∉ B → I.v i (I.a i) < I.val i B) ∧ (I.b i ∉ B → I.v i (I.b i) < I.val i B) ∧
      I.val i B < I.val i (I.R i \ B) ∧ I.topE i B ∉ B ∧ I.topE i B ∈ I.R i ∧ (¬ I.Locked i → I.topE i B = I.a i ∧ I.a i ∉ B) := by
  have hB := I.tab_sub i B h
  have h4 := h.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  have hl := h.2.1
  unfold Safe at hl
  have htop : I.topE i B = if I.a i ∈ B then I.b i else I.a i := by
    unfold topE
    have : B = {I.a i, I.d i} ↔ I.a i ∈ B := by
      constructor
      · rintro rfl; simp
      · intro ha
        rcases h.2.2 with h | h | h | h
        · exact absurd ha ((I.subT3_iff i hB).1 h.2.1)
        · rw [h.2] at ha; simp [n1, n3] at ha
        · rw [h.2.1] at ha; simp [n2, n3] at ha
        · exact h.2
    simp only [this]
  have hL : I.Locked i → I.v i (I.a i) < I.v i (I.b i) + I.v i (I.d i) := fun h => h.2.1
  rw [htop, I.card4 i h4 hB, I.val4 i h4 hB]
  have h' := h.2.2
  rw [I.subT3_iff i hB, I.card4 i h4 hB, I.eq4 i hB (I.sub2 i (I.bR i) (I.dR i)), I.eq4 i hB (I.sub2 i (I.cR i) (I.dR i)),
    I.eq4 i hB (I.sub2 i (I.aR i) (I.dR i)), I.val4 i h4 hB] at h'
  refine ⟨?_, ?_, ?_, by rw [← I.val4 i h4 hB]; omega, ?_, ?_, ?_⟩ <;>
  by_cases ka : I.a i ∈ B <;> by_cases kb : I.b i ∈ B <;> by_cases kc : I.c i ∈ B <;> by_cases kd : I.d i ∈ B <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ka, kb, kc, kd] at h' ⊢ <;> first | omega | tauto | (by_cases hLL : I.Locked i <;> simp only [hLL, true_implies, not_true, not_false_eq_true, false_and, true_and, false_or, or_false] at h' hL ⊢ <;> omega)

/-- a row of the table: `E = R ∖ B` is the only edge -/
theorem tab_edge (i : A) (B T : Finset G) (h : I.Tab i B) : I.IsEdge i B T ↔ T = I.R i \ B := by
  have hB := I.tab_sub i B h
  have h4 := h.1
  have hn := I.tab_num i B h
  have hER : I.R i \ B ⊆ I.R i := sdiff_subset
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  by_cases hT : T ⊆ I.R i
  swap
  · exact ⟨fun h => absurd (I.edge_sub i h) hT, by rintro rfl; exact absurd hER hT⟩
  rw [I.edge_mem i hT, I.eq4 i hT hER]
  rw [I.card4 i h4 hB, I.val4 i h4 hER, I.val4 i h4 hB] at hn
  rw [I.val4 i h4 hT, I.val4 i h4 hB]
  replace hn := And.intro hn.1 (And.intro hn.2.1 (And.intro hn.2.2.1 hn.2.2.2.1))
  by_cases ka : I.a i ∈ B <;> by_cases kb : I.b i ∈ B <;> by_cases kc : I.c i ∈ B <;> by_cases kd : I.d i ∈ B <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ka, kb, kc, kd, Nat.reduceAdd, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, OfNat.one_ne_ofNat, Nat.reduceEqDiff] at hn ⊢ <;>
  by_cases ha : I.a i ∈ T <;> by_cases hb : I.b i ∈ T <;> by_cases hc : I.c i ∈ T <;> by_cases hd : I.d i ∈ T <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ha, hb, hc, hd] <;> omega

theorem tab_facts (i : A) (B : Finset G) (h : I.Tab i B) :
    I.Adm i B ∧ B ⊆ I.R i ∧ B.card = 2 ∧ (I.R i \ B).card = 2 ∧ I.topE i B ∈ I.R i \ B ∧ I.Safe i (I.R i \ B) ∧
      (¬ I.Locked i → I.topE i B = I.a i) := by
  have hB := I.tab_sub i B h
  have h4 := h.1
  have hn := I.tab_num i B h
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  have hc : (I.R i).card = 4 := by rw [I.card4 i h4 (subset_refl _)]; simp [aR, bR, cR, dR]
  refine ⟨?_, hB, hn.1, by rw [card_sdiff_of_subset hB, hc, hn.1], mem_sdiff.2 ⟨hn.2.2.2.2.2.1, hn.2.2.2.2.1⟩, ?_, fun hL => (hn.2.2.2.2.2.2 hL).1⟩
  · rcases h.2.2 with h' | h' | h' | h'
    · exact Or.inr (Or.inr (Or.inr (Or.inl h'.2)))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
      have hL := h'.1.2
      refine ⟨?_, hn.1, ?_⟩
      · rw [I.subT3_iff i hB, h'.2]; simp [n1, n3]
      · rw [h'.2]; unfold val; rw [sum_pair n5]; omega
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hn.1, ?_⟩)))
      · rw [I.subT3_iff i hB, h'.2.1]; simp [n2, n3]
      · rw [h'.2.1]; unfold val; rw [sum_pair n6]; exact h'.2.2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h'))))
  · unfold Safe
    rw [Finset.sdiff_sdiff_eq_self hB]; exact hn.2.2.2.1.le

/-- edges are not empty -/
theorem edge_nonempty (i : A) (B T : Finset G) (h : I.IsEdge i B T) : T.Nonempty := by
  rw [nonempty_iff_ne_empty]; rintro rfl
  have := h.2.1
  simp [val] at this

/-- there are no edges at an absolutely safe base -/
theorem no_edge_safe (i : A) (B T : Finset G) (hs : I.Safe i B) : ¬ I.IsEdge i B T := by
  intro h
  have := I.val_mono i h.1
  have := h.2.1
  unfold Safe at hs; omega

/-- every edge at an admissible base is admissible, and an edge with three goods is {b,c,d} of a light agent with base {a} -/
theorem edge_shape (i : A) (B T : Finset G) (ha : I.Adm i B) (h : I.IsEdge i B T) :
    (∃ g ∈ I.R i, T = {g}) ∨ (T.card = 2 ∧ I.Adm i T) ∨ (I.Light i ∧ B = {I.a i} ∧ T = I.T3 i) := by
  have hT := I.edge_sub i h
  have one : T.card = 1 → ∃ g ∈ I.R i, T = {g} := fun h1 => by
    obtain ⟨g, rfl⟩ := card_eq_one.1 h1
    exact ⟨g, hT (mem_singleton_self g), rfl⟩
  have hs : ¬ I.Safe i B := fun hs => I.no_edge_safe i B T hs h
  by_cases h2 : 2 ≤ B.card
  · by_cases hk : I.Mild i ∧ B = I.K i
    · rw [hk.2, I.edge_lazy i hk.1] at h
      exact Or.inl ⟨_, I.aR i, h⟩
    · have ht := I.tab_of_live i B ha h2 hs hk
      rw [I.tab_edge i B T ht] at h
      have hf := I.tab_facts i B ht
      subst h
      exact Or.inr (Or.inl ⟨hf.2.2.2.1, Or.inr (Or.inr (Or.inl ⟨hT, hf.2.2.2.2.2.1⟩))⟩)
  · have hB := I.adm_sub i ha
    have hcase : B = ∅ ∨ B = {I.a i} ∨ B = {I.b i} ∨ B = {I.c i} ∨ B = {I.d i} := by
      rcases Nat.lt_or_ge B.card 1 with h0 | h0
      · exact Or.inl (card_eq_zero.1 (by omega))
      · obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : B.card = 1)
        rcases (I.mem_R i g).1 (hB (mem_singleton_self g)) with rfl | rfl | rfl | rfl <;> simp
    by_cases h3 : I.Rank3 i
    · rcases hcase with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (one (I.edge_low i _ T (Or.inl rfl) h))
      · rw [I.edge_a_rank3 i h3] at h
        refine Or.inr (Or.inl ⟨by rw [h, card_pair (I.ne_bc i)], Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, by rw [h, card_pair (I.ne_bc i)], ?_⟩)))⟩)
        · rw [h]; intro g; simp only [T3, mem_insert, mem_singleton]; tauto
        · rw [h]; unfold val; rw [sum_pair (I.ne_bc i)]; exact (I.num3 i h3).2.2.2
      · exact Or.inl (one (I.edge_low i _ T (Or.inr (Or.inr (Or.inr ⟨h3, rfl⟩))) h))
      · exact Or.inl (one (I.edge_low i _ T (Or.inr (Or.inl rfl)) h))
      · exact Or.inl (one (I.edge_low i _ T (Or.inr (Or.inr (Or.inl rfl))) h))
    · rcases hcase with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (one (I.edge_low i _ T (Or.inl rfl) h))
      · by_cases hl : I.Light i
        · exact Or.inr (Or.inr ⟨hl, rfl, (I.edge_a_light i hl T).1 h⟩)
        · have := (I.edge_a i hl h3 T).1 h
          exact Or.inr (Or.inl ⟨this.2.1, Or.inr (Or.inr (Or.inr (Or.inl this)))⟩)
      · rcases (I.edge_b i h3 T).1 h with h | ⟨h, hm⟩
        · exact Or.inl ⟨_, I.aR i, h⟩
        · have hc : T.card = 2 := by rw [h]; exact card_pair (fun e => h3 e.symm)
          refine Or.inr (Or.inl ⟨hc, ?_⟩)
          have hne := (I.num4 i h3)
          by_cases hm' : I.v i (I.c i) + I.v i (I.d i) < I.v i (I.a i)
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨h3, hm, hm'⟩, h⟩))))
          · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, hc, ?_⟩)))
            · rw [h]; intro g; simp only [T3, K, mem_insert, mem_singleton]; tauto
            · rw [h]; unfold val K; rw [sum_pair (fun e => h3 e.symm)]; omega
      · exact Or.inl (one (I.edge_low i _ T (Or.inr (Or.inl rfl)) h))
      · exact Or.inl (one (I.edge_low i _ T (Or.inr (Or.inr (Or.inl rfl))) h))

/-- every edge at an admissible base is admissible -/
theorem edge_adm (i : A) (B T : Finset G) (ha : I.Adm i B) (h : I.IsEdge i B T) : I.Adm i T := by
  rcases I.edge_shape i B T ha h with h | h | ⟨hl, _, rfl⟩
  exacts [Or.inr (Or.inl h), h.2, Or.inr (Or.inr (Or.inl ⟨I.T3_sub i, I.safe_T3 i hl⟩))]

/-- an edge with three goods is {b,c,d} of a light agent with base {a} -/
theorem edge_three (i : A) (B T : Finset G) (ha : I.Adm i B) (h : I.IsEdge i B T) (h3 : 3 ≤ T.card) :
    I.Light i ∧ B = {I.a i} ∧ T = I.T3 i := by
  rcases I.edge_shape i B T ha h with ⟨g, _, rfl⟩ | h | h
  · simp at h3
  · omega
  · exact h

/-- no edge has four goods -/
theorem edge_card (i : A) (B T : Finset G) (ha : I.Adm i B) (h : I.IsEdge i B T) : T.card ≤ 3 := by
  rcases I.edge_shape i B T ha h with ⟨g, _, rfl⟩ | h | h
  · simp
  · omega
  · rw [h.2.2]; exact card_le_three

/-- edges with two or more goods of a mild agent at {a} contain b and one of c, d -/
theorem edge_mild_a (i : A) (T : Finset G) (hm : I.Mild i) (h : I.IsEdge i {I.a i} T) (h2 : 2 ≤ T.card) :
    I.b i ∈ T ∧ (T ∩ I.K i).Nonempty := by
  have h4 := hm.1
  have hm' := hm.2
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i h4
  have N := I.num4 i h4
  have hT := I.edge_sub i h
  have hK : I.c i ∈ T ∨ I.d i ∈ T → (T ∩ I.K i).Nonempty := by
    rintro (h | h)
    exacts [⟨_, mem_inter.2 ⟨h, by simp [K]⟩⟩, ⟨_, mem_inter.2 ⟨h, by simp [K]⟩⟩]
  suffices I.b i ∈ T ∧ (I.c i ∈ T ∨ I.d i ∈ T) from ⟨this.1, hK this.2⟩
  rw [I.edge_mem i hT, I.val4 i h4 hT, I.val4 i h4 (I.sub1 i (I.aR i))] at h
  rw [I.card4 i h4 hT] at h2
  by_cases ha : I.a i ∈ T <;> by_cases hb : I.b i ∈ T <;> by_cases hc : I.c i ∈ T <;> by_cases hd : I.d i ∈ T <;>
    simp only [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, h4, mem_singleton, mem_insert, mem_sdiff, notMem_empty, K, T3, aR, bR, cR, dR, ite_true, ite_false, not_true, not_false_eq_true, true_and, and_true, false_and, and_false, or_false, false_or, true_or, or_true, true_implies, false_implies, iff_false, iff_true, false_iff, true_iff, implies_true, not_and, not_or, ha, hb, hc, hd] at h h2 ⊢ <;> omega

theorem exists_minimal_subset (i : A) (B S : Finset G) (h : I.val i B < I.val i S) :
    ∃ T, (T ⊆ S ∧ I.val i B < I.val i T) ∧ ∀ T', T' ⊂ T → ¬ (T' ⊆ S ∧ I.val i B < I.val i T') := by
  have hne : ((S.powerset).filter fun T => I.val i B < I.val i T).Nonempty := ⟨S, by simp [h]⟩
  obtain ⟨T, hT, hmin⟩ := exists_min_image _ card hne
  simp only [mem_filter, mem_powerset] at hT hmin
  exact ⟨T, hT, fun T' h' hc => by have := hmin T' hc; have := card_lt_card h'; omega⟩

/-- a set of goods outside `B` worth more than `B` contains an edge -/
theorem exists_edge (i : A) (B S : Finset G) (hd : Disjoint S B) (h : I.val i B < I.val i S) : ∃ T ⊆ S, I.IsEdge i B T := by
  obtain ⟨T, hT, hmin⟩ := I.exists_minimal_subset i B S h
  refine ⟨T, hT.1, ?_⟩
  rw [isEdge_iff]
  have key : ∀ g ∈ T, I.val i T ≤ I.val i B + I.v i g := by
    intro g hg
    by_contra hcon
    have e : I.v i g + I.val i (T.erase g) = I.val i T := add_sum_erase T _ hg
    exact hmin (T.erase g) (erase_ssubset hg) ⟨(erase_subset _ _).trans hT.1, by omega⟩
  refine ⟨fun g hg => ?_, fun g hg => disjoint_left.1 hd (hT.1 hg), hT.2, key⟩
  by_contra hR
  have : I.v i g = 0 := by have := (not_congr (I.pos_iff i g)).2 hR; omega
  have := key g hg; have := hT.2; omega



/-- a valid split is an EFX₀ allocation -/
theorem split_efx (P : State A G) (X : G → A) (hX : ∀ i, ∀ g ∈ P i, X g = i)
    (hs : ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ univ.filter fun g => X g = i) : EFX0G I.v X := by
  intro i j hij h hh
  by_contra hcon
  push Not at hcon
  have hsub : P i ⊆ univ.filter fun g => X g = i := fun g hg => by simp [hX i g hg]
  have h1 := I.val_mono i hsub
  set S := ((univ.filter fun g => X g = j).erase h).filter fun g => g ∈ I.R i with hS
  have h2 : I.val i S = ∑ g ∈ (univ.filter fun g => X g = j).erase h, I.v i g := by
    unfold val
    rw [hS, sum_filter]
    refine sum_congr rfl fun g _ => ?_
    split_ifs with hg
    · rfl
    · have := (not_congr (I.pos_iff i g)).2 hg; omega
  have hd : Disjoint S (P i) := by
    rw [disjoint_left]
    intro g hg hg'
    simp only [hS, mem_filter, mem_erase, mem_univ, true_and] at hg
    exact hij ((hX i g hg').symm.trans hg.1.2)
  have h3 : I.val i (univ.filter fun g => X g = i) = ∑ g ∈ univ.filter (fun g => X g = i), I.v i g := rfl
  obtain ⟨T, hT, he⟩ := I.exists_edge i (P i) S hd (by omega)
  refine hs j i T (Ne.symm hij) he ?_
  have hT' : T ⊆ (univ.filter fun g => X g = j).erase h := hT.trans (filter_subset _ _)
  exact lt_of_le_of_lt hT' (erase_ssubset (by simp [hh]))

/-! ### Lemma 3.1 as it is stated in the paper -/

/-- **edges, (a)**. For an agent with three goods `d = c`, so `{b,c,d} = {b,c}` -/
theorem edges_a (i : A) :
    (∀ B T, (B = ∅ ∨ B = {I.c i} ∨ B = {I.d i}) → I.IsEdge i B T → T.card = 1) ∧
    (∀ T, I.IsEdge i {I.b i} T → T.card = 1 ∨ (¬ I.Rank3 i ∧ T = I.K i ∧ I.v i (I.b i) < I.v i (I.c i) + I.v i (I.d i))) ∧
    (¬ I.Rank3 i → ∀ T, I.IsEdge i {I.b i} T ↔ T = {I.a i} ∨ (T = I.K i ∧ I.v i (I.b i) < I.v i (I.c i) + I.v i (I.d i))) ∧
    (∀ T, I.IsEdge i {I.a i} T → (T ⊆ I.T3 i ∧ T.card = 2 ∧ I.v i (I.a i) < I.val i T) ∨ T = I.T3 i) ∧
    (I.Mild i → (∀ T, I.IsEdge i (I.K i) T ↔ T = {I.a i}) ∧ ∀ T, I.IsEdge i {I.a i} T → I.b i ∈ T ∧ (T ∩ I.K i).Nonempty) := by
  refine ⟨fun B T hB h => I.edge_low i B T (by tauto) h, fun T h => ?_, fun h4 => I.edge_b i h4, fun T h => ?_,
    fun hm => ⟨I.edge_lazy i hm, fun T h => ?_⟩⟩
  · by_cases h3 : I.Rank3 i
    · exact Or.inl (I.edge_low i _ T (Or.inr (Or.inr (Or.inr ⟨h3, rfl⟩))) h)
    · rcases (I.edge_b i h3 T).1 h with rfl | h
      exacts [Or.inl (card_singleton _), Or.inr ⟨h3, h⟩]
  · by_cases h3 : I.Rank3 i
    · refine Or.inr (((I.edge_a_rank3 i h3 T).1 h).trans ?_)
      unfold T3; rw [show I.d i = I.c i from h3, pair_eq_singleton]
    · by_cases hl : I.Light i
      exacts [Or.inr ((I.edge_a_light i hl T).1 h), Or.inl ((I.edge_a i hl h3 T).1 h)]
  · refine I.edge_mild_a i T hm h ?_
    by_contra hc
    have h0 := card_pos.2 (I.edge_nonempty i _ T h)
    obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
    have h1 := h.2.1
    have hg := (I.mem_R i g).1 (I.edge_sub i h (mem_singleton_self g))
    have h2 := I.hab i; have h3 := I.hbc i; have h4 := I.vd_le i
    simp only [val, sum_singleton] at h1
    rcases hg with rfl | rfl | rfl | rfl <;> omega

/-- **edges, (b)** -/
theorem edges_b (i : A) (B : Finset G) (ha : I.Adm i B) (h2 : 2 ≤ B.card) (hs : ¬ I.Safe i B) (hk : ¬ (I.Mild i ∧ B = I.K i)) :
    ¬ I.Rank3 i ∧ B.card = 2 ∧ (∀ T, I.IsEdge i B T ↔ T = I.R i \ B) ∧ I.Safe i (I.R i \ B) ∧
    (¬ I.Locked i → B ⊆ I.T3 i ∧ I.v i (I.a i) < I.val i B) ∧
    (I.Locked i → B = {I.b i, I.d i} ∨ B = {I.a i, I.d i} ∨ (B = {I.c i, I.d i} ∧ I.v i (I.a i) < I.v i (I.c i) + I.v i (I.d i))) := by
  have ht := I.tab_of_live i B ha h2 hs hk
  have hf := I.tab_facts i B ht
  refine ⟨ht.1, hf.2.2.1, fun T => I.tab_edge i B T ht, hf.2.2.2.2.2.1, fun hL => ?_, fun hL => ?_⟩
  · rcases ht.2.2 with h | h | h | h
    exacts [⟨h.2.1, h.2.2.2⟩, absurd h.1 hL, absurd h.1 hL, absurd h.1 hL]
  · rcases ht.2.2 with h | h | h | h
    exacts [absurd hL h.1, Or.inl h.2, Or.inr (Or.inr h.2), Or.inr (Or.inl h.2)]

/-- **edges, (c)** -/
theorem edges_c (i : A) (B T : Finset G) (ha : I.Adm i B) (h : I.IsEdge i B T) :
    I.Adm i T ∧ T.card ≤ 3 ∧ (T.card = 3 → T = I.T3 i ∧ B = {I.a i}) :=
  ⟨I.edge_adm i B T ha h, I.edge_card i B T ha h, fun h3 => (I.edge_three i B T ha h h3.ge).2.symm⟩

end Core
end EFX.K4
