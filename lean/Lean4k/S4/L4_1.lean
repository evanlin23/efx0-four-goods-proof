import Lean4k.S3.L3_0
/-! # Lemma 4.1: own improvement -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem low_iff (P : State A G) (hP : I.TT P) (i : A) (hm : I.Mild i) : I.Low P i ↔ I.phi i (P i) ≤ 0 := by
  rw [← (I.phi_low i hm (P i) (hP.adm i)).1]; exact ⟨(·.2), (⟨hm, ·⟩)⟩

theorem high_iff (P : State A G) (hP : I.TT P) (i : A) (hm : I.Mild i) : I.High P i ↔ 1 ≤ I.phi i (P i) := by
  have := (I.phi_low i hm (P i) (hP.adm i)).1
  constructor
  · rintro ⟨_, h⟩; by_contra hc; have := this.2 (by omega); omega
  · intro h; exact ⟨hm, by by_contra hc; have := this.1 (by omega); omega⟩

/-- if nobody loses φ and somebody gains, the new state is better -/
theorem better_of_phi (P P' : State A G) (hP : I.TT P) (hP' : I.TT P') (h : ∀ i, I.phi i (P i) ≤ I.phi i (P' i))
    (x : A) (hx : I.phi x (P x) < I.phi x (P' x)) : I.Better2 P P' := by
  classical
  have h1 : I.Phi P ≤ I.Phi P' := by
    unfold Phi
    refine card_le_card fun i hi => ?_
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact (I.high_iff P' hP' i hi.1).2 (((I.high_iff P hP i hi.1).1 hi).trans (h i))
  have h2 : I.Sig P < I.Sig P' := sum_lt_sum (fun i _ => h i) ⟨x, mem_univ _, hx⟩
  unfold Better2; omega

/-- a state in which nobody loses φ, somebody gains, every top `t` with `low_t ≠ ∅` is still held as a base by `z_t` or a member of `low_t`,
and which is valid, contradicts maximality -/
theorem no_improve (P P' : State A G) (hP : I.Max2 P) (hv : I.Valid P') (ha : ∀ i, I.Adm i (P' i))
    (h : ∀ i, I.phi i (P i) ≤ I.phi i (P' i)) (x : A) (hx : I.phi x (P x) < I.phi x (P' x))
    (ht : ∀ t, I.LowT P t → ∃ m, P' m = {t} ∧ I.a m = t ∧ (I.Zt P m ∨ I.Low P m)) : False := by
  have hP' : I.TT P' := I.lemma3_1 P P' hP.toTT hv ha ht fun i hi hn => by
    exfalso
    have h1 := (I.phi_low i hi.1 (P' i) (ha i)).1.1 hi.2
    exact hn ((I.low_iff P hP.toTT i hi.1).2 (by have := h i; omega))
  exact hP.max P' hP' (I.better_of_phi P P' hP.toTT hP' h x hx)

/-- if only free agents change their base, the tops stay where they are -/
theorem tops_of_free (P P' : State A G) (hP : I.TT P) (h : ∀ i, P' i ≠ P i → I.Free P i) :
    ∀ t, I.LowT P t → ∃ m, P' m = {t} ∧ I.a m = t ∧ (I.Zt P m ∨ I.Low P m) := by
  intro t ht
  obtain ⟨z, hz, ha, hf, _⟩ := I.zt_facts P hP t ht
  refine ⟨z, ?_, ha, Or.inl hz⟩
  rw [← ha, ← hz.2]
  by_contra hc; exact h z hc hf

/-- **Lemma 4.1.** -/
theorem lemma4_1 (P : State A G) (hP : I.Max2 P) (x : A) (hx : I.Free P x) (T : Finset G) (hT : T ⊆ P x ∪ J P)
    (ha : I.Adm x T) (hphi : I.phi x (P x) < I.phi x T) : ∃ y T', y ≠ x ∧ I.IsEdge y (P y) T' ∧ T' ⊂ T := by
  by_contra hcon
  push Not at hcon
  set P' : State A G := Function.update P x T with hP'
  have ex : P' x = T := Function.update_self _ _ _
  have ne : ∀ i, i ≠ x → P' i = P i := fun i hi => Function.update_of_ne hi _ _
  have hTd : ∀ j, j ≠ x → Disjoint T (P j) := fun j hj => disjoint_left.2 fun g hg hgj => by
    rcases mem_union.1 (hT hg) with h | h
    · exact disjoint_left.1 (hP.valid.disj j x hj) hgj h
    · exact (mem_J P g).1 h j hgj
  have adm' : ∀ i, I.Adm i (P' i) := fun i => by
    by_cases hi : i = x
    · subst hi; rwa [ex]
    · rw [ne i hi]; exact hP.adm i
  have phi' : ∀ i, I.phi i (P i) ≤ I.phi i (P' i) := fun i => by
    by_cases hi : i = x
    · subst hi; rw [ex]; exact hphi.le
    · rw [ne i hi]
  refine I.no_improve P P' hP ?_ adm' phi' x (by rwa [ex]) (I.tops_of_free P P' hP.toTT fun i hi => ?_)
  · refine I.lemma3_2 P P' hP.valid ⟨fun i => I.adm_sub i (adm' i), fun i j hij => ?_⟩ hP.adm adm' phi' (fun g hg => ?_)
      (fun i hi _ g hg => ?_) (fun i j T' hij hi _ hE => ?_)
    · by_cases hi : i = x
      · subst hi; rw [ex, ne j hij.symm]; exact hTd j hij.symm
      · by_cases hj : j = x
        · subst hj; rw [ex, ne i hi]; exact (hTd i hi).symm
        · rw [ne i hi, ne j hj]; exact hP.valid.disj i j hij
    · by_cases hgx : g ∈ P x
      · exact Or.inr ⟨x, hx, hgx⟩
      · refine Or.inl ((mem_J P g).2 fun i => ?_)
        by_cases hi : i = x
        · rwa [hi]
        · rw [← ne i hi]; exact (mem_J P' g).1 hg i
    · have hix : i = x := by by_contra h; exact hi (ne i h)
      subst hix
      rw [ex] at hg
      rcases mem_union.1 (hT hg) with h | h
      exacts [Or.inr ⟨i, hx, h⟩, Or.inl h]
    · have hix : i = x := by by_contra h; exact hi (ne i h)
      subst hix
      rw [ex]; rw [ne j hij.symm] at hE
      exact hcon j T' hij.symm hE
  · have hix : i = x := by by_contra h; exact hi (ne i h)
    rwa [hix]

theorem lemma4_1_card (P : State A G) (hP : I.Max2 P) (x : A) (hx : I.Free P x) (T : Finset G) (hT : T ⊆ P x ∪ J P)
    (ha : I.Adm x T) (hphi : I.phi x (P x) < I.phi x T) : 3 ≤ T.card := by
  obtain ⟨y, T', _, hE, hss⟩ := I.lemma4_1 P hP x hx T hT ha hphi
  by_contra hc
  have h1 := card_lt_card hss
  have h0 := card_pos.2 (I.edge_nonempty y _ T' hE)
  obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T'.card = 1)
  refine I.loose_not_needed P hP.valid g ?_ ⟨y, hE⟩
  rcases mem_union.1 (hT (hss.1 (mem_singleton_self g))) with h | h
  exacts [Or.inr ⟨x, hx, h⟩, Or.inl h]

end Core
end EFX.K4
