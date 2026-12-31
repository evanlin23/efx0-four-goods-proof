import Lean4k.Holdings.Claims
/-! # Section 3: values of the score, and Lemma 3.2(c), (d) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem score_safe (i : A) (B : Finset G) (h : B ⊆ I.R i) (hs : I.Safe i B) : I.score i B = 6 := by simp [score, h, hs]
theorem score_mid (i : A) (B : Finset G) (h : I.MidPair i B) : I.score i B = 5 := by
  unfold score; rw [if_neg fun h' => h.2.2.2.1 h'.2, if_pos h]
theorem score_le (i : A) (B : Finset G) : I.score i B ≤ 6 := by unfold score; split_ifs <;> omega
/-- a set with at most one good is not safe -/
theorem not_safe_one (i : A) (B : Finset G) (hB : B ⊆ I.R i) (h : B.card ≤ 1) : ¬ I.Safe i B := by
  have N := I.num4 i
  rw [I.safe_iff i hB, val_R, I.val4 i hB]
  rw [I.card4 i hB] at h
  by_cases ta : I.a i ∈ B <;> by_cases tb : I.b i ∈ B <;> by_cases tc : I.c i ∈ B <;> by_cases td : I.d i ∈ B <;>
    simp [ta, tb, tc, td] at h ⊢ <;> omega
theorem card_K (i : A) : (I.K i).card = 2 := card_pair (I.ne_cd i)
/-- `K_i` of a mild agent is neither safe nor a middle pair -/
theorem K_not (i : A) (h : I.Mild i) : ¬ I.Safe i (I.K i) ∧ ¬ I.MidPair i (I.K i) := by
  have N := I.num4 i
  unfold Mild at h
  refine ⟨?_, fun h' => ?_⟩
  · rw [I.safe_iff i (I.K_sub i), val_R, val_K]; omega
  · have := h'.2.2.1; rw [val_K] at this; omega
theorem score_one (i : A) (B : Finset G) (hB : B ⊆ I.R i) (h : B.card ≤ 1) : I.score i B =
    if B = {I.a i} then 4 else if B = {I.b i} then 3 else if B = {I.c i} then 2 else if B = {I.d i} then 1 else 0 := by
  have h1 := I.not_safe_one i B hB h
  have h2 : ¬ I.MidPair i B := fun h' => by have := h'.2.1; omega
  have h3 : ¬ B = I.K i := fun e => by have := I.card_K i; rw [← e] at this; omega
  unfold score; simp [h1, h2, h3]
theorem score_a (i : A) : I.score i {I.a i} = 4 := by rw [I.score_one i _ (I.sub1 i (I.aR i)) (by simp)]; simp
theorem score_b (i : A) : I.score i {I.b i} = 3 := by rw [I.score_one i _ (I.sub1 i (I.bR i)) (by simp)]; simp [(I.ne_ab i).symm]
theorem score_c (i : A) : I.score i {I.c i} = 2 := by
  rw [I.score_one i _ (I.sub1 i (I.cR i)) (by simp)]; simp [(I.ne_ac i).symm, (I.ne_bc i).symm]
theorem score_d (i : A) : I.score i {I.d i} = 1 := by
  rw [I.score_one i _ (I.sub1 i (I.dR i)) (by simp)]; simp [(I.ne_ad i).symm, (I.ne_bd i).symm, (I.ne_cd i).symm]
theorem score_empty (i : A) : I.score i ∅ = 0 := by
  rw [I.score_one i _ (empty_subset _) (by simp)]; simp [(singleton_ne_empty _).symm]
theorem score_K (i : A) (h : I.Mild i) : I.score i (I.K i) = 3 := by
  have h1 := I.K_not i h
  have h2 : I.K i ≠ {I.a i} := fun e => by have := I.card_K i; rw [e] at this; simp at this
  unfold score; rw [if_neg fun h' => h1.1 h'.2, if_neg h1.2, if_neg h2, if_pos (.inr ⟨h, rfl⟩)]

/-- the rows of the table of Definition 2.1, with the scores and the values -/
theorem hold_cases (i : A) (B : Finset G) (hB : I.Hold i B) :
    (B = ∅ ∧ I.score i B = 0 ∧ I.val i B = 0) ∨ (B = {I.d i} ∧ I.score i B = 1 ∧ I.val i B = I.v i (I.d i)) ∨
    (B = {I.c i} ∧ I.score i B = 2 ∧ I.val i B = I.v i (I.c i)) ∨ (B = {I.b i} ∧ I.score i B = 3 ∧ I.val i B = I.v i (I.b i)) ∨
    ((I.Mild i ∧ B = I.K i) ∧ I.score i B = 3 ∧ I.val i B = I.v i (I.c i) + I.v i (I.d i)) ∨
    (B = {I.a i} ∧ I.score i B = 4 ∧ I.val i B = I.v i (I.a i)) ∨ (I.MidPair i B ∧ I.score i B = 5 ∧ I.v i (I.a i) < I.val i B) ∨
    ((B ⊆ I.R i ∧ I.Safe i B) ∧ I.score i B = 6 ∧ True) := by
  rcases hB with rfl | ⟨g, hg, rfl⟩ | ⟨hm, rfl⟩ | h | h
  · exact .inl ⟨rfl, I.score_empty i, by simp [val]⟩
  · rcases (I.mem_R i g).1 hg with rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, I.score_a i, I.val_one i _⟩)))))
    · exact .inr (.inr (.inr (.inl ⟨rfl, I.score_b i, I.val_one i _⟩)))
    · exact .inr (.inr (.inl ⟨rfl, I.score_c i, I.val_one i _⟩))
    · exact .inr (.inl ⟨rfl, I.score_d i, I.val_one i _⟩)
  · exact .inr (.inr (.inr (.inr (.inl ⟨⟨hm, rfl⟩, I.score_K i hm, I.val_K i⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h, I.score_mid i B h, h.2.2.1⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h, I.score_safe i B h.1 h.2, trivial⟩))))))

/-- a mild agent whose score is less than 4 wants its top -/
theorem low_claim (i : A) (B : Finset G) (hm : I.Mild i) (hB : I.Hold i B) (h : I.score i B < 4) : I.Claim i B {I.a i} := by
  have N := I.num4 i
  have ha := I.aR i
  rcases I.hold_cases i B hB with h' | h' | h' | h' | h' | h' | h' | h'
  · exact (I.claim_low i B (.inl h'.1) _).2 ⟨_, ha, rfl, by omega⟩
  · exact (I.claim_low i B (.inr (.inr h'.1)) _).2 ⟨_, ha, rfl, by omega⟩
  · exact (I.claim_low i B (.inr (.inl h'.1)) _).2 ⟨_, ha, rfl, by omega⟩
  · rw [h'.1]; exact (I.claim_b i _).2 (.inl rfl)
  · rw [h'.1.2]; exact (I.claim_K i hm _).2 rfl
  all_goals omega
/-- the score 3 -/
theorem score_three (i : A) (B : Finset G) (hB : I.Hold i B) (h : I.score i B = 3) : B = {I.b i} ∨ (I.Mild i ∧ B = I.K i) := by
  rcases I.hold_cases i B hB with h' | h' | h' | h' | h' | h' | h' | h' <;> first | omega | exact .inl h'.1 | exact .inr h'.1
/-- a holding with at least two goods that is not safe is a middle pair or `K_i` of a mild agent -/
theorem hold_two (i : A) (B : Finset G) (hB : I.Hold i B) (h : 2 ≤ B.card) (hs : ¬ I.Safe i B) : I.MidPair i B ∨ (I.Mild i ∧ B = I.K i) := by
  rcases hB with rfl | ⟨g, _, rfl⟩ | h' | h' | h'
  exacts [by simp at h, by simp at h, .inr h', .inl h', absurd h'.2 hs]
/-- a claim is not empty -/
theorem claim_ne (i : A) (B T : Finset G) (h : I.Claim i B T) : T.Nonempty := by
  rw [nonempty_iff_ne_empty]; rintro rfl; have := h.2.1; simp [val] at this
/-- the claim `{b, c, d}` and the pair `K` -/
theorem T3_facts (i : A) : (I.T3 i).card = 3 ∧ I.Safe i (I.T3 i) ∧ I.T3 i ⊆ I.R i ∧ I.K i ⊂ I.T3 i ∧ (I.K i).card = 2 ∧ I.b i ∉ I.K i ∧
    I.a i ∉ I.T3 i := by
  have N := I.num4 i
  have M := I.mem_tab i
  refine ⟨?_, ?_, I.T3_sub i, ?_, I.card_K i, M.1.2.1, M.2.1⟩
  · rw [I.card4 i (I.T3_sub i)]; simp [M]
  · rw [I.safe_iff i (I.T3_sub i), val_R, val_T3]; omega
  · refine ⟨fun g => ?_, fun h => M.1.2.1 (h M.2.2.1)⟩
    simp only [K, T3, mem_insert, mem_singleton]; tauto
/-- a claim of a mild agent at its top contains `b` and one of `c`, `d` -/
theorem claim_top (i : A) (hm : I.Mild i) (T : Finset G) (h : I.Claim i {I.a i} T) : I.b i ∈ T ∧ (∃ g ∈ I.K i, g ∈ T) ∧ 2 ≤ T.card := by
  have N := I.num4 i
  have M := I.mem_tab i
  unfold Mild at hm
  rcases (I.claim_a i T).1 h with ⟨h1, h2, h3⟩ | ⟨_, rfl⟩
  · have hR := h1.trans (I.T3_sub i)
    have ha := (I.subT3_iff i hR).1 h1
    have h2' := h2
    rw [I.card4 i hR] at h2'
    rw [I.val4 i hR] at h3
    have : I.b i ∈ T ∧ (I.c i ∈ T ∨ I.d i ∈ T) := by
      by_cases tb : I.b i ∈ T <;> by_cases tc : I.c i ∈ T <;> by_cases td : I.d i ∈ T <;> simp [ha, tb, tc, td] at h2' h3 ⊢; omega
    exact ⟨this.1, this.2.elim (fun h => ⟨_, M.1.2.2.1, h⟩) (fun h => ⟨_, M.1.2.2.2, h⟩), h2.ge⟩
  · exact ⟨M.2.2.1, ⟨_, M.1.2.2.1, M.2.2.2.1⟩, by rw [(I.T3_facts i).1]; omega⟩

/-- a pair without `a` that is worth more than `a` is a middle pair or safe -/
theorem pair_hold (i : A) (T : Finset G) (h : T ⊆ I.R i) (ha : I.a i ∉ T) (h2 : T.card = 2) (hv : I.v i (I.a i) < I.val i T) :
    I.Hold i T ∧ 5 ≤ I.score i T := by
  by_cases hs : I.Safe i T
  · exact ⟨.inr (.inr (.inr (.inr ⟨h, hs⟩))), by rw [I.score_safe i T h hs]; omega⟩
  · have : I.MidPair i T := ⟨h, h2, hv, hs, fun e => absurd (by rw [e]; simp) ha⟩
    exact ⟨.inr (.inr (.inr (.inl this))), by rw [I.score_mid i T this]⟩

/-- Lemma 3.2(c) -/
theorem claim_hold (i : A) (B T : Finset G) (hB : I.Hold i B) (h : I.Claim i B T) :
    I.Hold i T ∧ T.card ≤ 3 ∧ (T.card = 3 → B = {I.a i}) ∧
    (I.score i B < I.score i T ∨ (I.Mild i ∧ B = {I.b i} ∧ T = I.K i ∧ I.score i T = I.score i B)) := by
  have N := I.num4 i
  have M := I.mem_tab i
  have hTR := I.claim_sub i h
  have one : ∀ g ∈ I.R i, I.val i B < I.v i g → I.score i B ≤ 2 →
      (I.score i B = 0 ∨ I.score i B = 1 ∧ I.val i B = I.v i (I.d i) ∨ I.score i B = 2 ∧ I.val i B = I.v i (I.c i)) → I.score i B < I.score i {g} := by
    intro g hg h1 h2 h3
    rcases (I.mem_R i g).1 hg with rfl | rfl | rfl | rfl
    · rw [score_a]; omega
    · rw [score_b]; omega
    · rw [score_c]; omega
    · rw [score_d]; omega
  have low : (B = ∅ ∨ B = {I.c i} ∨ B = {I.d i}) → I.score i B ≤ 2 →
      (I.score i B = 0 ∨ I.score i B = 1 ∧ I.val i B = I.v i (I.d i) ∨ I.score i B = 2 ∧ I.val i B = I.v i (I.c i)) → I.Hold i T ∧ T.card ≤ 3 ∧
      (T.card = 3 → B = {I.a i}) ∧ (I.score i B < I.score i T ∨ (I.Mild i ∧ B = {I.b i} ∧ T = I.K i ∧ I.score i T = I.score i B)) := by
    intro h1 h2 h3
    obtain ⟨g, hg, rfl, hv⟩ := (I.claim_low i B h1 T).1 h
    exact ⟨.inr (.inl ⟨g, hg, rfl⟩), by simp, by simp, .inl (one g hg hv h2 h3)⟩
  have top : I.Hold i {I.a i} := .inr (.inl ⟨_, I.aR i, rfl⟩)
  rcases I.hold_cases i B hB with h' | h' | h' | h' | h' | h' | h' | h'
  · exact low (.inl h'.1) (by omega) (by omega)
  · exact low (.inr (.inr h'.1)) (by omega) (by omega)
  · exact low (.inr (.inl h'.1)) (by omega) (by omega)
  · rw [h'.1] at h ⊢
    rcases (I.claim_b i T).1 h with rfl | ⟨hb, rfl⟩
    · exact ⟨top, by simp, by simp, .inl (by rw [score_a, score_b]; omega)⟩
    · by_cases hm : I.Mild i
      · exact ⟨.inr (.inr (.inl ⟨hm, rfl⟩)), by rw [card_K]; omega, by rw [card_K]; omega, .inr ⟨hm, rfl, rfl, by rw [I.score_K i hm, score_b]⟩⟩
      · have : I.v i (I.a i) < I.v i (I.c i) + I.v i (I.d i) := by unfold Mild at hm; omega
        have := I.pair_hold i (I.K i) (I.K_sub i) M.1.1 (I.card_K i) (by rwa [val_K])
        exact ⟨this.1, by rw [card_K]; omega, by rw [card_K]; omega, .inl (by rw [score_b]; omega)⟩
  · rw [h'.1.2] at h ⊢
    obtain rfl := (I.claim_K i h'.1.1 T).1 h
    exact ⟨top, by simp, by simp, .inl (by rw [score_a, I.score_K i h'.1.1]; omega)⟩
  · rw [h'.1] at h ⊢
    rcases (I.claim_a i T).1 h with ⟨h1, h2, h3⟩ | ⟨_, rfl⟩
    · have := I.pair_hold i T hTR ((I.subT3_iff i hTR).1 h1) h2 h3
      exact ⟨this.1, by omega, by omega, .inl (by rw [score_a]; omega)⟩
    · have F := I.T3_facts i
      exact ⟨.inr (.inr (.inr (.inr ⟨F.2.2.1, F.2.1⟩))), F.1.le, fun _ => rfl, .inl (by rw [score_a, I.score_safe i _ F.2.2.1 F.2.1]; omega)⟩
  · have hc := I.mid_claim i B h'.1
    obtain rfl := (hc.2 T).1 h
    have h2 : (I.R i \ B).card = 2 := by
      rw [card_sdiff_of_subset h'.1.1, h'.1.2.1, I.card4 i (subset_refl _)]; simp [aR, bR, cR, dR]
    exact ⟨.inr (.inr (.inr (.inr ⟨sdiff_subset, hc.1⟩))), by omega, by omega, .inl (by rw [I.score_safe i _ sdiff_subset hc.1]; omega)⟩
  · exact absurd h (I.claim_safe i B h'.1.2 T)

/-- Lemma 3.2(d) -/
theorem claim_pass (i : A) (B B' T : Finset G) (hB : I.Hold i B) (hB' : I.Hold i B') (hs : I.score i B ≤ I.score i B')
    (h : I.Claim i B' T) : (Disjoint T B → ∃ T', T' ⊆ T ∧ I.Claim i B T') ∧ ∀ g, T = {g} → I.Claim i B {g} := by
  have N := I.num4 i
  have hTR := I.claim_sub i h
  by_cases hv : I.val i B ≤ I.val i B'
  · have hT := h.2.1
    refine ⟨fun hd => I.claim_in i B T (fun g hg => mem_sdiff.2 ⟨hTR hg, disjoint_left.1 hd hg⟩) (by omega), ?_⟩
    rintro g rfl
    rw [val_one] at hT
    refine (I.claim_iff i B _).2 ⟨hTR, fun g' hg' hB => ?_, by rw [val_one]; omega, fun g' hg' => by rw [mem_singleton.1 hg', val_one]; omega⟩
    rw [mem_singleton.1 hg'] at hB
    have := I.val_mono i (singleton_subset_iff.2 hB); rw [val_one] at this; omega
  have hsafe : ¬ I.Safe i B' := fun h' => I.claim_safe i B' h' T h
  have hK : I.Mild i → B = I.K i → B' = {I.b i} →
      (Disjoint T B → ∃ T', T' ⊆ T ∧ I.Claim i B T') ∧ ∀ g, T = {g} → I.Claim i B {g} := by
    rintro hm rfl rfl
    rcases (I.claim_b i T).1 h with rfl | ⟨_, rfl⟩
    · have := (I.claim_K i hm _).2 rfl
      exact ⟨fun _ => ⟨_, subset_refl _, this⟩, fun g hg => hg ▸ this⟩
    · refine ⟨fun hd => absurd (disjoint_self_iff_empty _ |>.1 hd) ?_, fun g hg => ?_⟩
      · intro e; have := I.card_K i; rw [e] at this; simp at this
      · have := I.card_K i; rw [hg] at this; simp at this
  have hM : I.MidPair i B → I.MidPair i B' →
      (Disjoint T B → ∃ T', T' ⊆ T ∧ I.Claim i B T') ∧ ∀ g, T = {g} → I.Claim i B {g} := by
    intro h1 h2
    obtain rfl := ((I.mid_claim i B' h2).2 T).1 h
    refine ⟨fun hd => ?_, fun g hg => ?_⟩
    · exfalso
      have : B ⊆ B' := fun g hg => by
        by_contra hc; exact disjoint_left.1 hd (mem_sdiff.2 ⟨h1.1 hg, hc⟩) hg
      rw [eq_of_subset_of_card_le this (by rw [h1.2.1, h2.2.1])] at hv; exact hv le_rfl
    · have h3 : (I.R i \ B').card = 2 := by
        rw [card_sdiff_of_subset h2.1, h2.2.1, I.card4 i (subset_refl _)]; simp [aR, bR, cR, dR]
      rw [hg] at h3; simp at h3
  rcases I.hold_cases i B hB with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases I.hold_cases i B' hB' with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    first
    | omega
    | exact absurd h2.1.2 hsafe
    | exact hK h1.1.1 h1.1.2 h2.1
    | exact hM h1.1 h2.1
    | (have := h1.1.1; unfold Mild at this; omega)
    | (have := h2.1.1; unfold Mild at this; omega)

end Core
end EFX.K4
