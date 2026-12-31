import Lean4k.States.Kinds
/-! # Section 5: Lemma 5.1 (changes) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- some agents change their holdings such that this gives a state `P'`, and (E1) and (E2) hold -/
structure Changes (P P' : State A G) : Prop where
  state : I.IsState P'
  /-- (E1) -/
  drop : ∀ x, I.score x (P' x) < I.score x (P x) → I.Leader P x ∧ (P' x = {I.b x} ∨ P' x = I.K x)
  fall : ∀ x, I.Leader P x → P' x = {I.b x} → ∀ i, ¬ I.K x ⊂ P i
  /-- (E2) -/
  want : ∀ g, I.Wanted P g → ∃ i, P' i = {g}
  low : ∀ g, I.Wanted P g → (∃ i, I.Low P i ∧ I.a i = g) → ∃ z, I.Mild z ∧ I.a z = g ∧ P' z = {g}

variable {I} {P P' : State A G}
/-- Lemma 5.1(a) -/
theorem Changes.wanted (h : I.Changes P P') (hP : I.Valid P) (g : G) (hg : I.Wanted P' g) : I.Wanted P g := by
  obtain ⟨i, hi⟩ := hg
  by_cases hs : I.score i (P' i) < I.score i (P i)
  · obtain ⟨hl, h'⟩ := h.drop i hs
    have hg : g = I.a i := by
      rcases h' with h' | h' <;> rw [h'] at hi
      · rcases (I.claim_b i _).1 hi with e | ⟨_, e⟩
        · exact singleton_injective e
        · have := I.card_K i; rw [← e] at this; simp at this
      · exact singleton_injective ((I.claim_K i hl.1 _).1 hi)
    obtain ⟨j, hj, e⟩ := hl.2.2
    exact ⟨j, by rw [hg, ← e]; exact I.low_claim j _ hj.1 (hP.hold j) hj.2⟩
  · exact ⟨i, (I.claim_pass i _ _ _ (hP.hold i) (h.state.hold i) (not_lt.1 hs) hi).2 g rfl⟩
theorem Changes.low_top (h : I.Changes P P') (_hP : I.Valid P) (i : A) (hi : I.Low P' i) : ∃ j, I.Low P j ∧ I.a j = I.a i := by
  by_cases hj : I.Low P i
  · exact ⟨i, hj, rfl⟩
  · have h1 : ¬ I.score i (P i) < 4 := fun h' => hj ⟨hi.1, h'⟩
    have h2 := hi.2
    exact (h.drop i (by omega)).1.2.2
/-- Lemma 5.1(b) -/
theorem Changes.clean (h : I.Changes P P') (hP : I.Valid P) (m : A) (hm : ¬ I.Frozen P m) (S : Finset G) (hS : S ⊆ P m ∪ J P)
    (hc : I.Clean P m S) (y : A) (T : Finset G) (hy : y ≠ m) (hT : I.Claim y (P' y) T) (hTS : T ⊂ S) :
    I.Leader P y ∧ P' y = {I.b y} ∧ T = I.K y := by
  have hw : ∀ g ∈ S, ¬ I.Wanted P' g := fun g hg hw => hP.not_wanted m hm g (hS hg) (h.wanted hP g hw)
  have h2 : 2 ≤ T.card := by
    by_contra hlt
    have hne := card_pos.2 (I.claim_ne y _ T hT)
    obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
    exact hw g (hTS.1 (mem_singleton_self g)) ⟨y, hT⟩
  by_cases hs : I.score y (P' y) < I.score y (P y)
  · obtain ⟨hl, h'⟩ := h.drop y hs
    rcases h' with h' | h' <;> rw [h'] at hT
    · rcases (I.claim_b y _).1 hT with rfl | ⟨_, e⟩
      · simp at h2
      · exact ⟨hl, h', e⟩
    · obtain rfl := (I.claim_K y hl.1 _).1 hT
      simp at h2
  · exfalso
    obtain ⟨T', h1, h2⟩ := (I.claim_pass y _ _ _ (hP.hold y) (h.state.hold y) (not_lt.1 hs) hT).1 <| disjoint_left.2 fun g hg hy' => by
      rcases mem_union.1 (hS (hTS.1 hg)) with h' | h'
      · exact hy (hP.toIsState.uniq hy' h')
      · exact (mem_J g).1 h' y hy'
    exact hc y T' hy h2 (h1.trans_ssubset hTS)
/-- Lemma 5.1(c) -/
theorem Changes.valid (h : I.Changes P P') (hP : I.Valid P) (hc : ∀ i, P' i ≠ P i → 3 ≤ (P' i).card → I.Clean P' i (P' i)) : I.Valid P' := by
  refine ⟨h.state, fun g hg => h.want g (h.wanted hP g hg), fun i j T hj hT hlt => ?_, fun i hi => ?_⟩
  · have h2 : 2 ≤ T.card := by
      by_contra hlt'
      have hne := card_pos.2 (I.claim_ne j _ T hT)
      obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
      obtain ⟨k, hk⟩ := h.want g (h.wanted hP g ⟨j, hT⟩)
      obtain rfl := h.state.uniq (i := i) (j := k) (hlt.1 (mem_singleton_self g)) (by rw [hk]; simp)
      rw [hk] at hlt; exact hlt.2 (subset_refl _)
    have h3 := card_lt_card hlt
    by_cases he : P' i = P i
    · have hf : ¬ I.Frozen P i := fun ⟨g, hg, _⟩ => by rw [he, hg, card_singleton] at h3; omega
      rw [he] at hlt
      obtain ⟨hl, h4, rfl⟩ := h.clean hP i hf (P i) subset_union_left (hP.v2 i) j T hj hT hlt
      exact h.fall j hl h4 i hlt
    · exact hc i he (by omega) j T hj hT hlt
  · obtain ⟨j, hj, e⟩ := h.low_top hP i hi
    obtain ⟨z, h1, h2, h3⟩ := h.low (I.a i) ⟨j, e ▸ I.low_claim j _ hj.1 (hP.hold j) hj.2⟩ ⟨j, hj, e⟩
    exact ⟨z, h1, h2, h3⟩

end Core
end EFX.K4
