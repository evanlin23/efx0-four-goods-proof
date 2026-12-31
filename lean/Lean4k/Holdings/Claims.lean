import Lean4k.Holdings.Sets
/-! # Section 3: Lemma 3.2(a), (b) (claims) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the best good outside a middle pair `B`; `key P w` is `kg w (P w)` for a middle agent and for a leader -/
noncomputable def kg (i : A) (B : Finset G) : G := open Classical in if I.a i ∈ B then I.b i else I.a i
theorem key_eq (P : State A G) (w : A) : I.key P w = I.kg w (P w) := rfl

/-- the value of the holdings with at most two goods -/
theorem val_one (i : A) (x : G) : I.val i {x} = I.v i x := sum_singleton _ _
theorem val_two (i : A) {x y : G} (h : x ≠ y) : I.val i {x, y} = I.v i x + I.v i y := sum_pair h
theorem val_K (i : A) : I.val i (I.K i) = I.v i (I.c i) + I.v i (I.d i) := I.val_two i (I.ne_cd i)
theorem val_T3 (i : A) : I.val i (I.T3 i) = I.v i (I.b i) + I.v i (I.c i) + I.v i (I.d i) := by
  unfold val T3; rw [sum_insert (by simp [I.ne_bc, I.ne_bd]), sum_pair (I.ne_cd i)]; omega
theorem val_R (i : A) : I.val i (I.R i) = I.v i (I.a i) + I.v i (I.b i) + I.v i (I.c i) + I.v i (I.d i) := by
  rw [I.val4 i (subset_refl _)]; simp [aR, bR, cR, dR]

/-- which of the goods `a, b, c, d` are in the sets of the table -/
theorem mem_tab (i : A) : (I.a i ∉ I.K i ∧ I.b i ∉ I.K i ∧ I.c i ∈ I.K i ∧ I.d i ∈ I.K i) ∧
    (I.a i ∉ I.T3 i ∧ I.b i ∈ I.T3 i ∧ I.c i ∈ I.T3 i ∧ I.d i ∈ I.T3 i) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i
  simp [K, T3, *]

/-- Lemma 3.2(a) at `∅`, `{c}`, `{d}`: the claims are the better single goods -/
theorem claim_low (i : A) (B : Finset G) (hB : B = ∅ ∨ B = {I.c i} ∨ B = {I.d i}) (T : Finset G) :
    I.Claim i B T ↔ ∃ g ∈ I.R i, T = {g} ∧ I.val i B < I.v i g := by
  have N := I.num4 i
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i
  have hBR : B ⊆ I.R i := by
    rcases hB with rfl | rfl | rfl
    exacts [empty_subset _, I.sub1 i (I.cR i), I.sub1 i (I.dR i)]
  -- a good outside `B` that is not worth more than `B` is worth less than `B`, and only `d` at `{c}` is one
  have hv : I.val i B ≤ I.v i (I.c i) := by
    rcases hB with rfl | rfl | rfl
    · simp [val]
    · rw [val_one]
    · rw [val_one]; omega
  constructor
  · intro h
    have hT := I.claim_sub i h
    by_cases hg : ∃ g ∈ T, I.val i B < I.v i g
    · obtain ⟨g, hgT, hg⟩ := hg
      refine ⟨g, hT hgT, ?_, hg⟩
      by_contra hne
      have := h.2.2 {g} ((singleton_subset_iff.2 hgT).ssubset_of_ne fun e => hne e.symm)
      rw [val_one] at this; omega
    · push Not at hg
      exfalso
      have h1 := (I.claim_mem i hT).1 h
      have h2 := (I.all4 i hT _).1 hg
      rw [I.val4 i hT] at h1
      rcases hB with rfl | rfl | rfl
      · simp only [val, sum_empty] at h1 h2
        by_cases ta : I.a i ∈ T <;> by_cases tb : I.b i ∈ T <;> by_cases tc : I.c i ∈ T <;> by_cases td : I.d i ∈ T <;>
          simp only [ta, tb, tc, td, if_true, if_false, true_imp_iff, false_imp_iff, true_and, and_true] at h1 h2 <;> omega
      · rw [val_one] at h1 h2
        by_cases ta : I.a i ∈ T <;> by_cases tb : I.b i ∈ T <;> by_cases tc : I.c i ∈ T <;> by_cases td : I.d i ∈ T <;>
          simp [ta, tb, tc, td] at h1 h2 <;> omega
      · rw [val_one] at h1 h2
        by_cases ta : I.a i ∈ T <;> by_cases tb : I.b i ∈ T <;> by_cases tc : I.c i ∈ T <;> by_cases td : I.d i ∈ T <;>
          simp [ta, tb, tc, td] at h1 h2 <;> omega
  · rintro ⟨g, hg, rfl, h⟩
    refine (I.claim_iff i _ _).2 ⟨I.sub1 i hg, ?_, by rwa [val_one], ?_⟩
    · intro g' hg' hB'
      rw [mem_singleton.1 hg'] at hB'
      have := I.val_mono i (singleton_subset_iff.2 hB'); rw [val_one] at this; omega
    · intro g' hg'; rw [mem_singleton.1 hg', val_one]; omega
/-- Lemma 3.2(a) at `{b}` -/
theorem claim_b (i : A) (T : Finset G) : I.Claim i {I.b i} T ↔
    T = {I.a i} ∨ (I.v i (I.b i) < I.v i (I.c i) + I.v i (I.d i) ∧ T = I.K i) := by
  have N := I.num4 i
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i
  have M := I.mem_tab i
  by_cases hT : T ⊆ I.R i
  swap
  · refine ⟨fun h => absurd (I.claim_sub i h) hT, ?_⟩
    rintro (rfl | ⟨_, rfl⟩)
    exacts [absurd (I.sub1 i (I.aR i)) hT, absurd (I.K_sub i) hT]
  rw [I.claim_mem i hT, I.val4 i hT, val_one, I.eq4 i hT (I.sub1 i (I.aR i)), I.eq4 i hT (I.K_sub i)]
  by_cases ta : I.a i ∈ T <;> by_cases tb : I.b i ∈ T <;> by_cases tc : I.c i ∈ T <;> by_cases td : I.d i ∈ T <;>
    simp [ta, tb, tc, td, M, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12] <;> omega
/-- Lemma 3.2(a) at `{a}` -/
theorem claim_a (i : A) (T : Finset G) : I.Claim i {I.a i} T ↔
    (T ⊆ I.T3 i ∧ T.card = 2 ∧ I.v i (I.a i) < I.val i T) ∨
    ((∀ T', T' ⊆ I.T3 i → T'.card = 2 → I.val i T' ≤ I.v i (I.a i)) ∧ T = I.T3 i) := by
  have N := I.num4 i
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i
  have M := I.mem_tab i
  have hp : (∀ T', T' ⊆ I.T3 i → T'.card = 2 → I.val i T' ≤ I.v i (I.a i)) ↔ I.v i (I.b i) + I.v i (I.c i) ≤ I.v i (I.a i) := by
    constructor
    · intro h
      have := h {I.b i, I.c i} (by intro g; simp only [T3, mem_insert, mem_singleton]; tauto) (card_pair n4)
      rwa [I.val_two i n4] at this
    · intro h T' h1 h2
      have hR := h1.trans (I.T3_sub i)
      have ha := (I.subT3_iff i hR).1 h1
      rw [I.card4 i hR] at h2
      rw [I.val4 i hR]
      by_cases tb : I.b i ∈ T' <;> by_cases tc : I.c i ∈ T' <;> by_cases td : I.d i ∈ T' <;> simp [ha, tb, tc, td] at h2 ⊢ <;> omega
  rw [hp]
  by_cases hT : T ⊆ I.R i
  swap
  · refine ⟨fun h => absurd (I.claim_sub i h) hT, ?_⟩
    rintro (h | ⟨_, rfl⟩)
    exacts [absurd (h.1.trans (I.T3_sub i)) hT, absurd (I.T3_sub i) hT]
  rw [I.claim_mem i hT, I.subT3_iff i hT, I.val4 i hT, val_one, I.eq4 i hT (I.T3_sub i), I.card4 i hT]
  by_cases ta : I.a i ∈ T <;> by_cases tb : I.b i ∈ T <;> by_cases tc : I.c i ∈ T <;> by_cases td : I.d i ∈ T <;>
    simp [ta, tb, tc, td, M, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12] <;> omega
/-- Lemma 3.2(a) at `K_i` of a mild agent -/
theorem claim_K (i : A) (hm : I.Mild i) (T : Finset G) : I.Claim i (I.K i) T ↔ T = {I.a i} := by
  have N := I.num4 i
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i
  have M := I.mem_tab i
  have hm := hm
  unfold Mild at hm
  by_cases hT : T ⊆ I.R i
  swap
  · refine ⟨fun h => absurd (I.claim_sub i h) hT, ?_⟩
    rintro rfl; exact absurd (I.sub1 i (I.aR i)) hT
  rw [I.claim_mem i hT, I.val4 i hT, val_K, I.eq4 i hT (I.sub1 i (I.aR i))]
  by_cases ta : I.a i ∈ T <;> by_cases tb : I.b i ∈ T <;> by_cases tc : I.c i ∈ T <;> by_cases td : I.d i ∈ T <;>
    simp [ta, tb, tc, td, M, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12] <;> omega
/-- Lemma 3.2(a) at a safe set -/
theorem claim_safe (i : A) (B : Finset G) (hB : I.Safe i B) (T : Finset G) : ¬ I.Claim i B T := fun h => by
  have := I.val_mono i h.1; have := h.2.1; unfold Safe at hB; omega
/-- a set worth more than `B` outside `B` contains a claim -/
theorem claim_in (i : A) (B S : Finset G) (h : S ⊆ I.R i \ B) (hv : I.val i B < I.val i S) : ∃ T, T ⊆ S ∧ I.Claim i B T := by
  classical
  obtain ⟨T, hT, hmin⟩ := exists_min_image (S.powerset.filter fun T => I.val i B < I.val i T) card ⟨S, by simp [hv]⟩
  simp only [mem_filter, mem_powerset] at hT hmin
  refine ⟨T, hT.1, hT.1.trans h, hT.2, fun T' hT' => ?_⟩
  by_contra hc
  have := hmin T' ⟨hT'.1.trans hT.1, by omega⟩
  have := card_lt_card hT'; omega
/-- a holding that is not safe has a claim -/
theorem claim_exists (i : A) (B : Finset G) (h : ¬ I.Safe i B) : ∃ T, I.Claim i B T := by
  obtain ⟨T, _, h⟩ := I.claim_in i B _ (subset_refl _) (not_le.1 h); exact ⟨T, h⟩

/-- a middle pair is one of `{a, d}`, `{b, c}`, `{b, d}`, `{c, d}`, with the numbers that make it one -/
theorem mid_cases (i : A) (B : Finset G) (hB : I.MidPair i B) :
    (B = {I.a i, I.d i} ∧ I.v i (I.a i) + I.v i (I.d i) < I.v i (I.b i) + I.v i (I.c i) ∧ I.v i (I.a i) < I.v i (I.b i) + I.v i (I.d i)) ∨
    (B = {I.b i, I.c i} ∧ I.v i (I.a i) < I.v i (I.b i) + I.v i (I.c i) ∧ I.v i (I.b i) + I.v i (I.c i) < I.v i (I.a i) + I.v i (I.d i)) ∨
    (B = {I.b i, I.d i} ∧ I.v i (I.a i) < I.v i (I.b i) + I.v i (I.d i)) ∨
    (B = {I.c i, I.d i} ∧ I.v i (I.a i) < I.v i (I.c i) + I.v i (I.d i)) := by
  have N := I.num4 i
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i
  obtain ⟨hR, h2, h3, h4, h5⟩ := hB
  rw [I.safe_iff i hR, val_R] at h4
  rw [I.eq4 i hR (I.sub2 i (I.aR i) (I.dR i))] at h5 ⊢
  rw [I.eq4 i hR (I.sub2 i (I.bR i) (I.cR i)), I.eq4 i hR (I.sub2 i (I.bR i) (I.dR i)), I.eq4 i hR (I.sub2 i (I.cR i) (I.dR i))]
  rw [I.val4 i hR] at h3 h4
  rw [I.card4 i hR] at h2
  by_cases ta : I.a i ∈ B <;> by_cases tb : I.b i ∈ B <;> by_cases tc : I.c i ∈ B <;> by_cases td : I.d i ∈ B <;>
    simp [ta, tb, tc, td, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12] at h2 h3 h4 h5 ⊢ <;> omega
theorem safe_two (i : A) {x y : G} (hx : x ∈ I.R i) (hy : y ∈ I.R i) (hne : x ≠ y)  :
    I.Safe i {x, y} ↔ I.v i (I.a i) + I.v i (I.b i) + I.v i (I.c i) + I.v i (I.d i) ≤ 2 * (I.v i x + I.v i y) := by
  rw [I.safe_iff i (I.sub2 i hx hy), I.val_two i hne, val_R]

/-- Lemma 3.2(b): `E = R ∖ B` is safe and the only claim at a middle pair `B` -/
theorem mid_claim (i : A) (B : Finset G) (hB : I.MidPair i B) : I.Safe i (I.R i \ B) ∧ ∀ T, I.Claim i B T ↔ T = I.R i \ B := by
  have N := I.num4 i
  have hR := hB.1
  have hs := hB.2.2.2.1
  refine ⟨?_, fun T => ?_⟩
  · unfold Safe at hs ⊢; rw [Finset.sdiff_sdiff_eq_self hR]; omega
  have hc : (I.R i \ B).card = 2 := by
    rw [card_sdiff_of_subset hR, hB.2.1, I.card4 i (subset_refl _)]; simp [aR, bR, cR, dR]
  -- no single good is worth more than `B`
  have h1 : ∀ T, T.card ≤ 1 → T ⊆ I.R i → I.val i T ≤ I.val i B := fun T h1 h2 => by
    have ha := hB.2.2.1
    rw [I.card4 i h2] at h1
    rw [I.val4 i h2]
    by_cases ta : I.a i ∈ T <;> by_cases tb : I.b i ∈ T <;> by_cases tc : I.c i ∈ T <;> by_cases td : I.d i ∈ T <;>
      simp [ta, tb, tc, td] at h1 ⊢ <;> omega
  constructor
  · intro h
    refine (eq_of_subset_of_card_le h.1 ?_)
    by_contra hlt
    have := h1 T (by omega) (I.claim_sub i h); have := h.2.1; omega
  · rintro rfl
    refine ⟨subset_refl _, not_le.1 hs, fun T' h => h1 T' ?_ (h.1.trans sdiff_subset)⟩
    have := card_lt_card h; omega
/-- Lemma 3.2(b): the key good -/
theorem mid_key (i : A) (B : Finset G) (hB : I.MidPair i B) : I.kg i B ∈ I.R i \ B ∧ (∀ h ∈ I.R i \ B, I.v i h ≤ I.v i (I.kg i B)) ∧
    ∀ p ∈ B, I.Safe i {I.kg i B, p} ∨ I.MidPair i {I.kg i B, p} := by
  have N := I.num4 i
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i
  have ha := I.aR i; have hb := I.bR i; have hc := I.cR i; have hd := I.dR i
  have mid : ∀ x y, x ∈ I.R i → y ∈ I.R i → x ≠ y → I.v i (I.a i) < I.v i x + I.v i y →
      ¬ (I.v i (I.a i) + I.v i (I.b i) + I.v i (I.c i) + I.v i (I.d i) ≤ 2 * (I.v i x + I.v i y)) → I.v i (I.a i) < I.v i (I.b i) + I.v i (I.d i) →
      I.MidPair i {x, y} := fun x y hx hy h1 h2 h3 h4 =>
    ⟨I.sub2 i hx hy, card_pair h1, by rwa [I.val_two i h1], fun h => h3 ((I.safe_two i hx hy h1).1 h), fun _ => h4⟩
  have hR := hB.1
  have two : ∀ x y, x ∈ I.R i → y ∈ I.R i → x ≠ y →
      (I.v i (I.a i) + I.v i (I.b i) + I.v i (I.c i) + I.v i (I.d i) ≤ 2 * (I.v i x + I.v i y) ∨
        (I.v i (I.a i) < I.v i x + I.v i y ∧ I.v i (I.a i) < I.v i (I.b i) + I.v i (I.d i))) → I.Safe i {x, y} ∨ I.MidPair i {x, y} := by
    intro x y hx hy h1 h
    by_cases hs : I.Safe i {x, y}
    · exact .inl hs
    · have h2 := fun h' => hs ((I.safe_two i hx hy h1).2 h')
      have := h.resolve_left h2
      exact .inr (mid x y hx hy h1 this.1 h2 this.2)
  rcases I.mid_cases i B hB with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · have e : I.kg i {I.a i, I.d i} = I.b i := by simp [kg]
    rw [e]
    refine ⟨by simp [bR, n4, n5, n7], ?_, ?_⟩
    · intro h hh; simp only [mem_sdiff, mem_R, mem_insert, mem_singleton] at hh
      rcases hh.1 with rfl | rfl | rfl | rfl <;> first | omega | (exfalso; simp at hh)
    · intro p hp; rcases mem_insert.1 hp with rfl | hp
      · exact two _ _ hb ha n7 (by omega)
      · rw [mem_singleton.1 hp]; exact two _ _ hb hd n5 (by omega)
  all_goals
    rw [show ∀ B : Finset G, I.a i ∉ B → I.kg i B = I.a i from fun B h => by simp [kg, h]] <;>
      try simp [n1, n2, n3]
  all_goals
    refine ⟨I.aR i, ?_, ?_⟩
    · intro h hh _ _
      rcases (I.mem_R i h).1 hh with rfl | rfl | rfl | rfl <;> omega
  · exact ⟨two _ _ ha hb n1 (by omega), two _ _ ha hc n2 (by omega)⟩
  · exact ⟨two _ _ ha hb n1 (by omega), two _ _ ha hd n3 (by omega)⟩
  · exact ⟨two _ _ ha hc n2 (by omega), two _ _ ha hd n3 (by omega)⟩
/-- Lemma 3.2(b), the last part -/
theorem mid_other (i : A) (B : Finset G) (hB : I.MidPair i B) (p q : G) (hp : p ∈ B) (hq : q ∈ B) (hpq : q ≠ p)
    (hs : ¬ I.Safe i {I.kg i B, p}) (h : G) (hh : h ∈ I.R i \ B) : I.Safe i {h, q} := by
  have N := I.num4 i
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 i
  have ha := I.aR i; have hb := I.bR i; have hc := I.cR i; have hd := I.dR i
  have hkg : ∀ B : Finset G, I.a i ∉ B → I.kg i B = I.a i := fun B h => by simp [kg, h]
  have hqR := hB.1 hq
  have hpR := hB.1 hp
  have hne : h ≠ q := fun e => (mem_sdiff.1 hh).2 (e ▸ hq)
  rw [I.safe_two i (mem_sdiff.1 hh).1 hqR hne]
  have hkp : I.kg i B ≠ p := fun e => (mem_sdiff.1 (I.mid_key i B hB).1).2 (e ▸ hp)
  rw [I.safe_two i (mem_sdiff.1 (I.mid_key i B hB).1).1 hpR hkp] at hs
  obtain ⟨hhR, hhB⟩ := mem_sdiff.1 hh
  rcases I.mid_cases i B hB with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · rw [show I.kg i {I.a i, I.d i} = I.b i by simp [kg]] at hs
    simp only [mem_insert, mem_singleton] at hp hq hhB
    rcases (I.mem_R i h).1 hhR with rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | omega | simp_all
  all_goals
    rw [hkg _ (by simp [n1, n2, n3])] at hs
    simp only [mem_insert, mem_singleton] at hp hq hhB
    rcases (I.mem_R i h).1 hhR with rfl | rfl | rfl | rfl <;> rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | omega | simp_all

end Core
end EFX.K4
