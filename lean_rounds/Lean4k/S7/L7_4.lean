import Lean4k.S5.Kinds
/-! # Lemma 7.4: counting, for whole states -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

section
variable (P P' : State A G) (hP : I.TT P) (h : I.Exch P P')
include hP h

/-- a high agent that does not fall stays high -/
theorem high_stays (y : A) (hy : I.High P y) (hf : ¬ I.Falls P P' y) : I.High P' y := by
  have kc := I.kind_cases P P' hP y (h.kind y)
  rcases kc.2 with ⟨hle, _⟩ | ⟨_, _, e⟩ | ⟨hf', _⟩
  · have h1 := (I.high_iff P hP y hy.1).1 hy
    refine ⟨hy.1, ?_⟩
    by_contra hc
    have := (I.phi_low y hy.1 _ kc.1).1.1 (by omega); omega
  · exact ⟨hy.1, by have := I.low_a y _ e; omega⟩
  · exact absurd hf' hf

/-- the agent that balances the fall of `y` -/
theorem balance (y : A) (hf : I.Falls P P' y) : ∃ m, I.Low P m ∧ I.High P' m ∧ I.a m = I.a y ∧ P' m = {I.a y} := by
  rcases (I.kind_cases P P' hP y (h.kind y)).2 with ⟨_, hn⟩ | ⟨hH, _⟩ | ⟨_, _, m, h1, h2, h3⟩
  · exact absurd hf hn
  · exact absurd (I.inH_Q P y hH) (I.zt_facts' P y hf.1).2.1
  · exact ⟨m, h1, ⟨h1.1, by rw [h3, h2, val_single]⟩, h2, h3⟩

/-- agents that fall are balanced by different agents -/
theorem balance_inj (y y' m : A) (hf : I.Falls P P' y) (hf' : I.Falls P P' y') (hm : P' m = {I.a y}) (hm' : P' m = {I.a y'}) : y = y' := by
  have e : I.a y = I.a y' := singleton_injective (hm.symm.trans hm')
  exact I.unique_holder P hP.valid.toIsState (by rw [hf.1.2]; exact mem_singleton_self _) (by rw [hf'.1.2, e]; exact mem_singleton_self _)

theorem Phi_aux : ∃ φ : A → A, (∀ y, I.High P y → I.High P' (φ y)) ∧ (∀ y y', I.High P y → I.High P y' → φ y = φ y' → y = y') ∧
    ∀ y, I.High P y → φ y = y ∧ ¬ I.Falls P P' y ∨ I.Falls P P' y ∧ I.Low P (φ y) ∧ P' (φ y) = {I.a y} := by
  classical
  let φ : A → A := fun y => if hf : I.Falls P P' y then (I.balance P P' hP h y hf).choose else y
  have e1 : ∀ y, I.Falls P P' y → I.Low P (φ y) ∧ I.High P' (φ y) ∧ I.a (φ y) = I.a y ∧ P' (φ y) = {I.a y} := fun y hf => by
    simp only [φ, dif_pos hf]; exact (I.balance P P' hP h y hf).choose_spec
  have e2 : ∀ y, ¬ I.Falls P P' y → φ y = y := fun y hf => dif_neg hf
  refine ⟨φ, fun y hy => ?_, fun y y' hy hy' he => ?_, fun y hy => ?_⟩
  · by_cases hf : I.Falls P P' y
    · exact (e1 y hf).2.1
    · rw [e2 y hf]; exact I.high_stays P P' hP h y hy hf
  · have lh : ∀ z, I.High P z → ¬ I.Low P z := fun z hz hl => by have := hz.2; have := hl.2; omega
    by_cases hf : I.Falls P P' y <;> by_cases hf' : I.Falls P P' y'
    · exact I.balance_inj P P' hP h y y' (φ y) hf hf' (e1 y hf).2.2.2 (by rw [he]; exact (e1 y' hf').2.2.2)
    · rw [e2 y' hf'] at he; exact absurd (he ▸ (e1 y hf).1) (lh y' hy')
    · rw [e2 y hf] at he; exact absurd (he ▸ (e1 y' hf').1) (lh y hy)
    · rwa [e2 y hf, e2 y' hf'] at he
  · by_cases hf : I.Falls P P' y
    · exact Or.inr ⟨hf, (e1 y hf).1, (e1 y hf).2.2.2⟩
    · exact Or.inl ⟨e2 y hf, hf⟩

/-- high agents never decrease in an exchange: every agent that falls is balanced by the member of low_t that gets its good -/
theorem Phi_le : I.Phi P ≤ I.Phi P' := by
  classical
  obtain ⟨φ, h1, h2, _⟩ := I.Phi_aux P P' hP h
  unfold Phi
  refine card_le_card_of_injOn φ (fun y hy => ?_) (fun y hy y' hy' e => ?_)
  · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy ⊢; exact h1 y hy
  · simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy hy'; exact h2 y y' hy hy' e

/-- a low agent that becomes high and does not balance a fall -/
theorem Phi_lt (m : A) (hm : I.Low P m) (hm' : I.High P' m) (hf : ∀ y, I.Falls P P' y → P' m ≠ {I.a y}) : I.Phi P < I.Phi P' := by
  classical
  obtain ⟨φ, h1, h2, h3⟩ := I.Phi_aux P P' hP h
  unfold Phi
  have hsub : (univ.filter fun i => I.High P i).image φ ⊆ (univ.filter fun i => I.High P' i).erase m := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    simp only [mem_filter, mem_univ, true_and] at hy
    refine mem_erase.2 ⟨fun e => ?_, by simp only [mem_filter, mem_univ, true_and]; exact h1 y hy⟩
    rcases h3 y hy with ⟨e', _⟩ | ⟨h4, _, h5⟩
    · rw [e'] at e; subst e; have := hm.2; have := hy.2; omega
    · rw [e] at h5; exact hf y h4 h5
  have hmem : m ∈ univ.filter fun i => I.High P' i := by simp only [mem_filter, mem_univ, true_and]; exact hm'
  have hc := card_le_card hsub
  rw [card_image_of_injOn (fun y hy y' hy' e => by
    simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hy hy'; exact h2 y y' hy hy' e), card_erase_of_mem hmem] at hc
  have := card_pos.2 ⟨m, hmem⟩
  omega

/-- the sum over the agents: `bal` picks for every agent that falls the one that balances it -/
theorem Sig_aux (h3 : ∀ y, I.InH P y → P' y ≠ {I.a y}) (m : A) (d : ℤ) (hd : 0 ≤ d)
    (hm : I.phi m (P m) + d ≤ I.phi m (P' m)) (hf : (∀ y, I.Falls P P' y → P' m ≠ {I.a y}) ∨ I.phi m (P m) + d + 1 ≤ I.phi m (P' m)) :
    I.Sig P + d ≤ I.Sig P' := by
  classical
  set Fa := univ.filter fun y => I.Falls P P' y with hFa
  have mF : ∀ y, y ∈ Fa ↔ I.Falls P P' y := by simp [hFa]
  have hbal : ∀ y ∈ Fa, ∃ z, I.Low P z ∧ P' z = {I.a y} ∧ I.a z = I.a y := fun y hy => by
    obtain ⟨z, h1, _, h2, h3⟩ := I.balance P P' hP h y ((mF y).1 hy); exact ⟨z, h1, h3, h2⟩
  choose! β hβ using hbal
  set B := Fa.image β with hB
  have inj : Set.InjOn β (Fa : Set A) := fun y hy y' hy' e =>
    I.balance_inj P P' hP h y y' (β y) ((mF y).1 hy) ((mF y').1 hy') (hβ y hy).2.1 (by rw [e]; exact (hβ y' hy').2.1)
  have hcard : B.card = Fa.card := card_image_of_injOn inj
  have mild : ∀ z ∈ B, I.phi z (P z) + 1 ≤ I.phi z (P' z) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    have hb := hβ y hy
    have h1 := (I.low_iff P hP _ hb.1.1).1 hb.1
    have h2 := (I.phi_mild _ hb.1.1).1
    rw [hb.2.1, ← hb.2.2]; omega
  have fall : ∀ y ∈ Fa, I.phi y (P' y) = I.phi y (P y) - 1 := by
    intro y hy
    have hy' := (mF y).1 hy
    have h1 := (I.zt_facts' P y hy'.1).2.2.2
    have h2 := I.phi_mild y hy'.1.1
    rcases hy'.2 with e | e <;> rw [e] <;> omega
  have stay : ∀ y, y ∉ Fa → I.phi y (P y) ≤ I.phi y (P' y) := by
    intro y hy
    rcases (I.kind_cases P P' hP y (h.kind y)).2 with ⟨hle, _⟩ | ⟨hH, _, e⟩ | ⟨hf', _⟩
    · exact hle
    · exact absurd e (h3 y hH)
    · exact absurd ((mF y).2 hf') hy
  have mnF : 0 < d → m ∉ Fa := fun hd hmF => by have := fall m hmF; omega
  -- termwise comparison
  have term : ∀ y ∈ (univ : Finset A), I.phi y (P y) + ((if y ∈ B then 1 else 0) - (if y ∈ Fa then 1 else 0) + (if y = m then d else 0)) ≤ I.phi y (P' y) := by
    intro y _
    have hBF : y ∈ B → y ∉ Fa := fun hb hf' => by have := mild y hb; have := fall y hf'; omega
    by_cases hyB : y ∈ B
    · have h1 := mild y hyB
      simp only [hyB, hBF hyB, if_true, if_false]
      by_cases hym : y = m
      · subst hym
        obtain ⟨z, hz, hz'⟩ := mem_image.1 hyB
        have : I.phi y (P y) + d + 1 ≤ I.phi y (P' y) := hf.resolve_left fun h => h z ((mF z).1 hz) (hz' ▸ (hβ z hz).2.1)
        simp only [if_true]; omega
      · simp only [hym, if_false]; omega
    · by_cases hyF : y ∈ Fa
      · have h1 := fall y hyF
        simp only [hyB, hyF, if_true, if_false]
        by_cases hym : y = m
        · subst hym
          have : ¬ 0 < d := fun hd => mnF hd hyF
          simp only [if_true]; omega
        · simp only [hym, if_false]; omega
      · have h1 := stay y hyF
        simp only [hyB, hyF, if_false]
        by_cases hym : y = m
        · subst hym; simp only [if_true]; omega
        · simp only [hym, if_false]; omega
  have hsum := sum_le_sum term
  have s1 : ∑ y, (if y ∈ B then (1:ℤ) else 0) = B.card := by simp
  have s2 : ∑ y, (if y ∈ Fa then (1:ℤ) else 0) = Fa.card := by simp
  have s3 : ∑ y, (if y = m then d else 0) = d := by simp
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, s1, s2, s3, hcard] at hsum
  unfold Sig; omega

/-- without kind (iii) the sum of the φ does not fall -/
theorem Sig_le (h3 : ∀ y, I.InH P y → P' y ≠ {I.a y}) : I.Sig P ≤ I.Sig P' := by
  by_cases hex : ∃ m, ¬ I.Falls P P' m ∧ ∀ y, I.Falls P P' y → P' m ≠ {I.a y}
  · obtain ⟨m, hm, hm'⟩ := hex
    have hle : I.phi m (P m) + 0 ≤ I.phi m (P' m) := by
      rcases (I.kind_cases P P' hP m (h.kind m)).2 with ⟨hle, _⟩ | ⟨hH, _, e⟩ | ⟨hf', _⟩
      · omega
      · exact absurd e (h3 m hH)
      · exact absurd hf' hm
    have := I.Sig_aux P P' hP h h3 m 0 (le_refl _) hle (Or.inl hm'); omega
  · push Not at hex
    by_cases hA : ∃ m, ¬ I.Falls P P' m
    · obtain ⟨m, hm⟩ := hA
      obtain ⟨y, hy, he⟩ := hex m hm
      obtain ⟨m', h1, _, h2, h4⟩ := I.balance P P' hP h y hy
      have h5 := (I.low_iff P hP m' h1.1).1 h1
      have h6 := (I.phi_mild m' h1.1).1
      rw [h2] at h6
      have h7 : I.phi m' (P' m') = 1 := by rw [h4]; exact h6
      have := I.Sig_aux P P' hP h h3 m' 0 (le_refl _) (by omega) (Or.inr (by omega)); omega
    · push Not at hA
      have e : (univ : Finset A) = ∅ ∨ (univ : Finset A).Nonempty := eq_empty_or_nonempty _
      rcases e with e | ⟨y, _⟩
      · unfold Sig; rw [e]; simp
      · obtain ⟨m, h1, _⟩ := I.balance P P' hP h y (hA y)
        have h5 := (I.low_iff P hP m h1.1).1 h1
        have h6 := (I.zt_facts' P m (hA m).1).2.2.2
        omega

/-- it rises if an agent rises that does not balance a fall, or that rises by more than 1 -/
theorem Sig_lt (h3 : ∀ y, I.InH P y → P' y ≠ {I.a y}) (m : A) (hm : I.phi m (P m) < I.phi m (P' m))
    (hf : (∀ y, I.Falls P P' y → P' m ≠ {I.a y}) ∨ I.phi m (P m) + 1 < I.phi m (P' m)) : I.Sig P < I.Sig P' := by
  have := I.Sig_aux P P' hP h h3 m 1 (by omega) (by omega) (hf.imp id fun h => by omega)
  omega

/-- Φ rises only if Σ rises: otherwise every low agent that becomes high gets the good of an agent that falls -/
theorem Phi_eq (h3 : ∀ y, I.InH P y → P' y ≠ {I.a y}) (hS : I.Sig P = I.Sig P') : I.Phi P = I.Phi P' := by
  classical
  refine le_antisymm (I.Phi_le P P' hP h) ?_
  have kc := fun y => I.kind_cases P P' hP y (h.kind y)
  have nofall : ∀ m, I.High P' m → ¬ I.Falls P P' m := fun m hm hf => by
    have h1 := (I.phi_mild m hf.1.1)
    have h2 := (I.phi_low m hm.1 _ (kc m).1).1
    have := hm.2
    rcases hf.2 with e | e <;> rw [e] at h2 this <;> omega
  have key : ∀ m, I.High P' m → ¬ I.High P m → ∃ y, I.Falls P P' y ∧ P' m = {I.a y} := fun m hm hn => by
    by_contra hc
    push Not at hc
    have hl : I.Low P m := ⟨hm.1, by by_contra h'; exact hn ⟨hm.1, by omega⟩⟩
    have h1 := (I.low_iff P hP m hm.1).1 hl
    have h2 := (I.phi_low m hm.1 _ (kc m).1).1
    have h4 := hm.2
    have := I.Sig_lt P P' hP h h3 m (by by_contra h'; have := h2.2 (by omega); omega) (Or.inl hc)
    omega
  choose! f hf using key
  unfold Phi
  refine card_le_card_of_injOn (fun m => if I.High P m then m else f m) (fun m hm => ?_) (fun m hm m' hm' e => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hm ⊢
    split_ifs with hc
    · exact hc
    · exact (I.zt_facts' P _ (hf m hm hc).1.1).2.2.1
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hm hm'
    simp only at e
    split_ifs at e with h1 h2 h2
    · exact e
    · exact absurd (e ▸ (hf m' hm' h2).1) (nofall m hm)
    · exact absurd (e ▸ (hf m hm h1).1) (nofall m' hm')
    · have e1 := (hf m hm h1).2
      have e2 := (hf m' hm' h2).2
      rw [← e] at e2
      exact I.unique_holder P' h.st (g := I.a (f m)) (by rw [e1]; exact mem_singleton_self _) (by rw [e2]; exact mem_singleton_self _)
end

end Core
end EFX.K4
