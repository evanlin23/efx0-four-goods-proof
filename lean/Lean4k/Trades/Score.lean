import Lean4k.Trades.Valid
/-! # Section 5: Lemma 5.5 (score of a trade) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P P' : State A G} {σ : Equiv.Perm A} {S : A → Finset G}
open Classical in
/-- `P'` with whole claims instead of halves: every middle agent of the trade gets `E` -/
noncomputable def whole (I : Core A G) (P P' : State A G) (σ : Equiv.Perm A) : State A G := fun x => if σ x ≠ x ∧ I.Middle P x then I.E P x else P' x
/-- neither the trade nor the trade with whole claims instead of halves raises the total score -/
structure Still (I : Core A G) (P P' : State A G) (σ : Equiv.Perm A) : Prop where
  le : I.tot P' ≤ I.tot P
  whole : I.tot (whole I P P' σ) ≤ I.tot P
/-- the leader `x` falls in the trade -/
def Falls (I : Core A G) (P P' : State A G) (x : A) : Prop := I.Leader P x ∧ (P' x = {I.b x} ∨ P' x = I.K x)

/-- the changes of the scores: every agent of a trade that is not a leader that falls gains at least 0, and at least 1 if it receives from a
leader that falls -/
theorem Trade.gain (h : I.Trade P σ S P') (hP : I.Valid P) (x : A) (hx : σ x ≠ x) :
    (I.Falls P P' x → I.score x (P x) = 4 ∧ I.score x (P' x) = 3) ∧
    (¬ I.Falls P P' x → I.score x (P x) ≤ I.score x (P' x)) ∧
    (I.Falls P P' (σ.symm x) → ¬ I.Falls P P' x ∧ I.score x (P x) < I.score x (P' x) ∧ I.Low P x ∧ S (σ.symm x) = {I.a x}) := by
  have hy := h.symm_ne x hx
  refine ⟨fun hf => ⟨by rw [hf.1.2.1, I.score_a], ?_⟩, fun hf => ?_, fun hf => ?_⟩
  · rcases hf.2 with e | e <;> rw [e]
    · exact I.score_b x
    · exact I.score_K x hf.1.1
  · by_contra hlt
    exact hf ((h.changes hP).drop x (by omega))
  · obtain ⟨h1, h2, h3⟩ := h.frozen _ hy (hP.leader_frozen _ hf.1)
    rw [Equiv.apply_symm_apply] at h2 h3
    obtain ⟨i, hi, e⟩ := hf.1.2.2
    obtain ⟨h4, h5⟩ := h3 ⟨i, hi, by rw [hf.1.2.1, e]⟩
    have hl : ¬ I.Leader P x := fun h' => h'.not.1 h4
    refine ⟨fun h' => hl h'.1, ?_, h4, by rw [h1, h5]⟩
    rcases h.recv' x hx with ⟨_, e⟩ | ⟨hm, _⟩ | ⟨h', _⟩
    · rw [e, h1, h5, I.score_a]; exact h4.2
    · have := I.score_mid x _ hm; have := h4.2; omega
    · exact absurd h' hl

/-- an agent outside the trade does not fall -/
theorem Trade.not_falls (h : I.Trade P σ S P') (x : A) (hx : σ x = x) : ¬ I.Falls P P' x := fun hf => by
  have h1 := hf.1.2.1
  rcases hf.2 with e | e <;> rw [h.rest x hx, h1] at e
  · exact I.ne_ab x (singleton_injective e)
  · have := I.card_K x; rw [← e] at this; simp at this
open Classical in
/-- we take each leader that falls together with the next agent -/
theorem Trade.pair (h : I.Trade P σ S P') (hP : I.Valid P) (x : A) :
    I.score x (P x) + (if I.Falls P P' (σ.symm x) then 1 else 0) ≤ I.score x (P' x) + (if I.Falls P P' x then 1 else 0) := by
  by_cases hx : σ x = x
  · have hx' : σ.symm x = x := (Equiv.symm_apply_eq σ).2 hx.symm
    rw [hx', if_neg (h.not_falls x hx), h.rest x hx]
  · obtain ⟨h1, h2, h3⟩ := h.gain hP x hx
    by_cases hf : I.Falls P P' x
    · rw [if_pos hf, if_neg fun h' => (h3 h').1 hf]; have := h1 hf; omega
    · rw [if_neg hf]
      have := h2 hf
      by_cases hf' : I.Falls P P' (σ.symm x)
      · rw [if_pos hf']; have := (h3 hf').2.1; omega
      · rw [if_neg hf']; omega
open Classical in
theorem Trade.sum_le (h : I.Trade P σ S P') (hP : I.Valid P) : I.tot P ≤ I.tot P' := by
  have h1 := sum_le_sum fun x (_ : x ∈ univ) => h.pair hP x
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ.symm fun x => if I.Falls P P' x then 1 else 0] at h1
  unfold tot; omega
open Classical in
/-- all these sums are zero -/
theorem Trade.tight (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.tot P' ≤ I.tot P) (x : A) :
    I.score x (P x) + (if I.Falls P P' (σ.symm x) then 1 else 0) = I.score x (P' x) + (if I.Falls P P' x then 1 else 0) := by
  have h2 : I.tot P = I.tot P' := le_antisymm (h.sum_le hN.valid) hq
  refine (sum_eq_sum_iff_of_le fun x (_ : x ∈ univ) => h.pair hN.valid x).1 ?_ x (mem_univ x)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ.symm fun x => if I.Falls P P' x then 1 else 0]
  unfold tot at h2; omega

/-- if no agent of a trade gains, then nobody receives by half and all agents are of the kinds of Lemma 5.5 -/
theorem Trade.score (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.tot P' ≤ I.tot P) : I.tot P' = I.tot P := le_antisymm hq (h.sum_le hN.valid)

/-- the kinds, when some agents may still receive by half -/
theorem Trade.pre (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.tot P' ≤ I.tot P) (x : A) (hx : σ x ≠ x) :
    I.Falls P P' x ∨
    ((P x = {I.b x} ∨ P x = I.K x) ∧ I.Low P x ∧ S (σ.symm x) = {I.a x} ∧ P' x = {I.a x} ∧ I.Falls P P' (σ.symm x)) ∨
    (P x = {I.b x} ∧ I.Mild x ∧ S (σ.symm x) = I.K x ∧ P' x = I.K x) ∨
    (I.Middle P x ∧ S (σ.symm x) = {I.key P x} ∧ I.E P x ⊆ P (σ.symm x) ∧ ¬ I.Falls P P' (σ.symm x)) := by
  have ht := h.tight hN hq x
  by_cases hf : I.Falls P P' x
  · exact .inl hf
  by_cases hf' : I.Falls P P' (σ.symm x)
  · obtain ⟨-, h1, h2, h3⟩ := (h.gain hN.valid x hx).2.2 hf'
    rw [if_neg hf, if_pos hf'] at ht
    have h4 : P' x = {I.a x} := by
      rcases h.recv' x hx with ⟨_, e⟩ | ⟨hm, _⟩ | ⟨h', _⟩
      · rw [e, h3]
      · have := I.score_mid x _ hm; have := h2.2; omega
      · exact absurd h2 h'.not.1
    rw [h4, I.score_a] at ht
    refine .inr (.inl ⟨?_, h2, h3, h4, hf'⟩)
    rcases I.score_three x _ (hN.valid.hold x) (by omega) with h' | h'
    exacts [.inl h', .inr h'.2]
  · rw [if_neg hf, if_neg hf'] at ht
    rcases h.recv' x hx with ⟨hc, e⟩ | ⟨hm, h1, h2, p, hp, _, e⟩ | ⟨h1, h2, e⟩
    · rcases (I.claim_hold x _ _ (hN.valid.hold x) hc).2.2.2 with h' | ⟨h1, h2, h3, _⟩
      · rw [← e] at h'; omega
      · exact .inr (.inr (.inl ⟨h2, h1, h3, e.trans h3⟩))
    · refine .inr (.inr (.inr ⟨hm, h1, fun g hg => (mem_union.1 (h2 hg)).resolve_right fun hJ => ?_, hf'⟩))
      refine disjoint_left.1 (hN.own.E_disj hN.valid x hm p hp fun hs => ?_) hg hJ
      have : I.score x {I.key P x, p} = 6 := I.score_safe x _ (I.sub2 x (mem_sdiff.1 (I.mid_key x _ hm).1).1 (hm.1 hp)) hs
      have h5 := I.score_mid x _ hm
      rw [e, h5] at ht; rw [this] at ht; omega
    · exact absurd ⟨h1, by rw [e]; exact h2⟩ hf

/-- the giver of an agent that receives by half has the holding `E_x` -/
theorem Trade.half (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.tot P' ≤ I.tot P) (x : A) (hx : σ x ≠ x) (hm : I.Middle P x) :
    P (σ.symm x) = I.E P x := by
  have h1 : I.E P x ⊆ P (σ.symm x) := by
    rcases h.pre hN hq x hx with h' | h' | h' | h'
    · exact absurd hm h'.1.not.2.1
    · have := h'.2.1.2; have := I.score_mid x _ hm; omega
    · have := hm.2.1; rw [h'.1] at this; simp at this
    · exact h'.2.2.1
  refine (eq_of_subset_of_card_le h1 ?_).symm
  rw [hm.card_E]
  rcases h.pre hN hq _ (h.symm_ne x hx) with h' | h' | h' | h'
  · rw [h'.1.card]; omega
  · rcases h'.1 with e | e <;> rw [e]
    · simp
    · rw [I.card_K]
  · rw [h'.1]; simp
  · rw [h'.1.2.1]

open Classical in
/-- if a trade does not raise the total score, then the middle agents in it can receive whole claims from the same givers -/
theorem Trade.whole (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.tot P' ≤ I.tot P) : ∃ S', I.Trade P σ S' (I.whole P P' σ) := by
  have hE : ∀ y, σ y ≠ y → I.Middle P (σ y) → P y = I.E P (σ y) := fun y hy hm => by
    have := h.half hN hq (σ y) (fun e => hy (σ.injective e)) hm
    rwa [Equiv.symm_apply_apply] at this
  have h2 : ∀ y, σ y ≠ y → I.Middle P (σ y) → (P y).card = 2 := fun y hy hm => by rw [hE y hy hm, hm.card_E]
  refine ⟨fun y => if I.Middle P (σ y) then P y else S y, ?_⟩
  · unfold Core.whole
    refine ⟨h.ring, fun y hy hf => ?_, fun y hy hf => ?_, fun y z hy hz hyz => ?_, fun y hy => ?_, fun y hy h3 => ?_, fun x hx hl hb => ?_,
      fun x hx => ?_⟩
    · obtain ⟨g, hg, _⟩ := id hf
      have : ¬ I.Middle P (σ y) := fun hm => by have := h2 y hy hm; rw [hg] at this; simp at this
      simp only [if_neg this]; exact h.frozen y hy hf
    · split_ifs
      · exact subset_union_left
      · exact h.free y hy hf
    · have hPS : ∀ y z, y ≠ z → σ z ≠ z → Disjoint (P y) (S z) := fun y z hyz hz => disjoint_left.2 fun g h1 h2 => by
        rcases mem_union.1 (h.sub z hz h2) with h3 | h3
        · exact hyz (hN.valid.toIsState.uniq h1 h3)
        · exact (mem_J g).1 h3 y h1
      split_ifs
      · exact hN.valid.disj y z hyz
      · exact hPS y z hyz hz
      · exact (hPS z y hyz.symm hy).symm
      · exact h.disj y z hy hz hyz
    · have hy' : σ (σ y) ≠ σ y := fun e => hy (σ.injective e)
      by_cases hm : I.Middle P (σ y)
      · simp only [if_pos hm, if_pos (And.intro hy' hm)]
        exact .inl ⟨by rw [hE y hy hm]; exact (hm.claim _).2 rfl, (hE y hy hm).symm⟩
      · simp only [if_neg hm, if_neg fun h' : σ (σ y) ≠ σ y ∧ _ => hm h'.2]
        rcases h.recv y hy with h' | h' | h'
        exacts [.inl h', absurd h'.1 hm, .inr (.inr h')]
    · split_ifs at h3 ⊢ with hm
      · have := h2 y hy hm; omega
      · exact h.clean y hy h3
    · rw [if_neg fun h' : σ x ≠ x ∧ I.Middle P x => hl.not.2.1 h'.2] at hb
      obtain ⟨h3, h4⟩ := h.fall x hx hl hb
      refine ⟨fun y hy => ?_, h4⟩
      split_ifs
      exacts [h4 y, h3 y hy]
    · simp only [if_neg fun h' : σ x ≠ x ∧ _ => h'.1 hx]; exact h.rest x hx
/-- nobody receives by half -/
theorem Trade.not_middle' (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.Still P P' σ) (x : A) (hx : σ x ≠ x) : ¬ I.Middle P x := fun hm => by
  obtain ⟨S', ht⟩ := h.whole hN hq.le
  have := ht.tight hN hq.whole x
  unfold Core.whole at this
  simp only [if_pos (And.intro hx hm)] at this
  rw [I.score_mid x _ hm, show I.score x (I.E P x) = 6 from I.score_safe x _ sdiff_subset (I.mid_claim x _ hm).1, if_neg fun h' => ?_] at this
  · omega
  · have h3 : (P (σ.symm x)).card = 2 := by rw [h.half hN hq.le x hx hm, hm.card_E]
    rw [h'.1.card] at h3; omega

/-- Lemma 5.5 -/
theorem Trade.kinds (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.Still P P' σ) (x : A) (hx : σ x ≠ x) :
    I.Falls P P' x ∨
    ((I.Soft P x ∨ I.Lazy P x) ∧ S (σ.symm x) = {I.a x} ∧ P' x = {I.a x} ∧ I.Falls P P' (σ.symm x)) ∨
    (I.Soft P x ∧ S (σ.symm x) = I.K x ∧ P' x = I.K x) := by
  -- an agent of the trade with the holding `{b}` is soft
  have hs : P x = {I.b x} → I.Low P x → I.Soft P x := fun hb hl => by
    refine ⟨⟨fun hf => ?_, ⟨_, I.low_claim x _ hl.1 (hN.valid.hold x) hl.2⟩, by rw [hb]; simp⟩, hl.1, hb⟩
    obtain ⟨h1, h2, -⟩ := h.frozen x hx hf
    have hx' : σ (σ x) ≠ σ x := fun e => hx (σ.injective e)
    have h3 := h.pre hN hq.le (σ x) hx'
    rw [Equiv.symm_apply_apply, h1, hb] at h3
    rw [hb] at h2
    rcases h3 with h' | h' | h' | h'
    · exact hN.valid.no_want _ (.inl h'.1) _ h2
    · have := h'.2.2.2.2.1.2.1; rw [hb] at this; exact I.ne_ab x (singleton_injective this).symm
    · have := I.card_K (σ x); rw [← h'.2.2.1] at this; simp at this
    · exact hN.valid.no_want _ (.inr h'.1) _ h2
  rcases h.pre hN hq.le x hx with h' | ⟨h1 | h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | h'
  · exact .inl h'
  · exact .inr (.inl ⟨.inl (hs h1 h2), h3⟩)
  · exact .inr (.inl ⟨.inr ⟨h2.1, h1⟩, h3⟩)
  · exact .inr (.inr ⟨hs h1 ⟨h2, by rw [h1, I.score_b]; omega⟩, h3⟩)
  · exact absurd h'.1 (h.not_middle' hN hq x hx)

/-- the first consequence: no middle agent is in a trade -/
theorem Trade.not_middle (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.Still P P' σ) (x : A) (hx : σ x ≠ x) : ¬ I.Middle P x := h.not_middle' hN hq x hx
/-- a holding of the new state is a set that is given, or the holding of an agent outside the trade -/
theorem Trade.holding (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.Still P P' σ) (x : A) (hx : σ x ≠ x) : P' x = S (σ.symm x) := by
  rcases h.kinds hN hq x hx with h' | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2⟩
  · rcases h.recv' x hx with h1 | h1 | h1
    exacts [h1.2, absurd h1.1 h'.1.not.2.1, h1.2.2]
  · rw [h1, h2]
  · rw [h1, h2]
/-- the second consequence: an agent that receives in full a set of at least two goods is soft and receives `K_x` -/
theorem Trade.full_two (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.Still P P' σ) (y : A) (hy : σ y ≠ y) (hc : I.Claim (σ y) (P (σ y)) (S y))
    (h2 : 2 ≤ (S y).card) : I.Soft P (σ y) ∧ S y = I.K (σ y) := by
  have hy' : σ (σ y) ≠ σ y := fun e => hy (σ.injective e)
  have h1 := h.kinds hN hq (σ y) hy'
  have h3 := h.holding hN hq (σ y) hy'
  rw [Equiv.symm_apply_apply] at h1 h3
  rcases h1 with h' | h' | h'
  · exfalso
    have h4 := h'.1.claim _ hc
    rcases h'.2 with e | e <;> rw [h3] at e <;> rw [e] at h4 h2
    · simp at h2
    · exact (I.mem_tab (σ y)).1.2.1 h4.1
  · rw [h'.2.1] at h2; simp at h2
  · exact ⟨h'.1, h'.2.1⟩

end Core
end EFX.K4
