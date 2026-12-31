import Lean4k.Holdings.Score
/-! # Section 4: Lemma 4.2 (kinds of agents) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P : State A G}
theorem mem_J (g : G) : g ∈ J P ↔ ∀ i, g ∉ P i := by simp [J]
/-- a good of a holding with owner `i` is in no other holding -/
theorem IsState.uniq (h : I.IsState P) {i j : A} {g : G} (hi : g ∈ P i) (hj : g ∈ P j) : i = j := by
  by_contra hne; exact disjoint_left.1 (h.disj i j hne) hi hj
theorem Hold.sub {i : A} {B : Finset G} (h : I.Hold i B) : B ⊆ I.R i := by
  rcases h with rfl | ⟨g, hg, rfl⟩ | ⟨_, rfl⟩ | h | h
  exacts [empty_subset _, I.sub1 i hg, I.K_sub i, h.1, h.1]

/-- Lemma 4.2(a) -/
theorem Valid.not_wanted (h : I.Valid P) (m : A) (hm : ¬ I.Frozen P m) (g : G) (hg : g ∈ P m ∪ J P) : ¬ I.Wanted P g := fun hw => by
  obtain ⟨i, hi⟩ := h.v1 g hw
  rcases mem_union.1 hg with hg | hg
  · obtain rfl := h.toIsState.uniq (i := i) (j := m) (by rw [hi]; simp) hg
    exact hm ⟨g, hi, hw⟩
  · exact (mem_J g).1 hg i (by rw [hi]; simp)
theorem Valid.two (h : I.Valid P) (m : A) (hm : ¬ I.Frozen P m) (j : A) (T : Finset G) (hT : I.Claim j (P j) T) (hs : T ⊆ P m ∪ J P) :
    2 ≤ T.card := by
  by_contra hlt
  have hne := card_pos.2 (I.claim_ne j _ T hT)
  obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
  exact h.not_wanted m hm g (hs (mem_singleton_self g)) ⟨j, hT⟩
theorem Valid.pair_clean (h : I.Valid P) (m : A) (hm : ¬ I.Frozen P m) (S : Finset G) (hS : S ⊆ P m ∪ J P) (hc : S.card ≤ 2) (j : A)
    (T : Finset G) (hT : I.Claim j (P j) T) : ¬ T ⊂ S := fun hlt => by
  have := h.two m hm j T hT (hlt.1.trans hS)
  have := card_lt_card hlt; omega
theorem Valid.J_not_wanted (h : I.Valid P) (g : G) (hg : g ∈ J P) : ¬ I.Wanted P g := fun ⟨i, hi⟩ => by
  obtain ⟨j, hj⟩ := h.v1 g ⟨i, hi⟩
  exact (mem_J g).1 hg j (by rw [hj]; simp)
/-- Lemma 4.2(b) -/
theorem Valid.low_leader (h : I.Valid P) (i : A) (hi : I.Low P i) : ∃ z, I.Leader P z ∧ I.a z = I.a i := by
  obtain ⟨z, h1, h2, h3⟩ := h.v3 i hi
  exact ⟨z, ⟨h1, by rw [h3, h2], i, hi, h2.symm⟩, h2⟩
theorem Valid.leader_frozen (h : I.Valid P) (z : A) (hz : I.Leader P z) : I.Frozen P z := by
  obtain ⟨_, h2, i, hi, e⟩ := hz
  exact ⟨_, h2, i, e ▸ I.low_claim i _ hi.1 (h.hold i) hi.2⟩
/-- Lemma 4.2(c) -/
theorem Valid.kinds (h : I.Valid P) (i : A) (T : Finset G) (hT : I.Claim i (P i) T) :
    I.Frozen P i ∨ I.Small P i ∨ I.Lazy P i ∨ I.Middle P i := by
  by_cases hf : I.Frozen P i
  · exact .inl hf
  by_cases hc : (P i).card ≤ 1
  · exact .inr (.inl ⟨hf, ⟨T, hT⟩, hc⟩)
  · rcases I.hold_two i _ (h.hold i) (by omega) (fun hs => I.claim_safe i _ hs T hT) with h' | h'
    exacts [.inr (.inr (.inr h')), .inr (.inr (.inl h'))]
theorem Valid.two_goods (_h : I.Valid P) (i : A) (hi : I.Lazy P i ∨ I.Middle P i) : ¬ I.Frozen P i ∧ (P i).card = 2 := by
  have : (P i).card = 2 := by
    rcases hi with h' | h'
    exacts [h'.2 ▸ I.card_K i, h'.2.1]
  exact ⟨fun ⟨g, hg, _⟩ => by rw [hg] at this; simp at this, this⟩
theorem Middle.card_E {q : A} (hq : I.Middle P q) : (I.E P q).card = 2 := by
  unfold E; rw [card_sdiff_of_subset hq.1, hq.2.1, I.card4 q (subset_refl _)]; simp [aR, bR, cR, dR]
/-- Lemma 4.2(d) -/
theorem Valid.no_want (_h : I.Valid P) (w : A) (hw : I.Leader P w ∨ I.Middle P w) (g : G) : ¬ I.Claim w (P w) {g} := fun h' => by
  rcases hw with hw | hw
  · have := I.claim_top w hw.1 _ (hw.2.1 ▸ h'); simp at this
  · have := Middle.card_E hw; rw [E, ← ((I.mid_claim w _ hw).2 _).1 h'] at this; simp at this
theorem Leader.claim {z : A} (hz : I.Leader P z) (T : Finset G) (hT : I.Claim z (P z) T) : I.b z ∈ T ∧ (∃ g ∈ I.K z, g ∈ T) ∧ 2 ≤ T.card := I.claim_top z hz.1 T (hz.2.1 ▸ hT)
/-- every claim of a leader or a middle agent contains its key good -/
theorem Valid.key_mem (_h : I.Valid P) (w : A) (hw : I.Leader P w ∨ I.Middle P w) (T : Finset G) (hT : I.Claim w (P w) T) : I.key P w ∈ T := by
  rcases hw with hw | hw
  · have : I.key P w = I.b w := by unfold Core.key; rw [if_pos]; rw [hw.2.1]; simp
    rw [this]; exact (I.claim_top w hw.1 T (hw.2.1 ▸ hT)).1
  · rw [((I.mid_claim w _ hw).2 _).1 hT]; exact (I.mid_key w _ hw).1

theorem Lazy.claim {i : A} (hi : I.Lazy P i) (T : Finset G) : I.Claim i (P i) T ↔ T = {I.a i} := by rw [hi.2]; exact I.claim_K i hi.1 T
theorem Middle.claim {q : A} (hq : I.Middle P q) (T : Finset G) : I.Claim q (P q) T ↔ T = I.E P q := (I.mid_claim q _ hq).2 T
theorem Soft.claim {i : A} (hi : I.Soft P i) (T : Finset G) : I.Claim i (P i) T ↔ T = {I.a i} ∨ T = I.K i := by
  rw [hi.2.2, I.claim_b i]; have := hi.2.1.1; tauto
theorem Lazy.not_middle {i : A} (hi : I.Lazy P i) : ¬ I.Middle P i := fun h => (I.K_not i hi.1).2 (hi.2 ▸ h)
theorem Lazy.low {i : A} (hi : I.Lazy P i) : I.Low P i := ⟨hi.1, by rw [hi.2, I.score_K i hi.1]; omega⟩
theorem Soft.low {i : A} (hi : I.Soft P i) : I.Low P i := ⟨hi.2.1, by rw [hi.2.2, I.score_b i]; omega⟩
theorem Leader.key {z : A} (hz : I.Leader P z) : I.key P z = I.b z := by unfold Core.key; rw [if_pos]; rw [hz.2.1]; simp
theorem Leader.card {z : A} (hz : I.Leader P z) : (P z).card = 1 := by rw [hz.2.1]; simp
/-- a leader is not mild with score less than 4, and not a middle agent -/
theorem Leader.not {z : A} (hz : I.Leader P z) : ¬ I.Low P z ∧ ¬ I.Middle P z ∧ ¬ I.Lazy P z ∧ ¬ I.Soft P z := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.2; rw [hz.2.1, I.score_a z] at this; omega
  · have := h.2.1; rw [hz.2.1] at this; simp at this
  · have := I.card_K z; rw [← h.2, hz.2.1] at this; simp at this
  · exact I.ne_ab z (singleton_injective (hz.2.1.symm.trans h.2.2))

end Core
end EFX.K4
