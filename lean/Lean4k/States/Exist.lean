import Lean4k.Holdings.Score
/-! # Section 4: Lemma 4.1 (the start state; a state that finishes gives an EFX₀ allocation) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the **start state** (Section 2.3): `D` is the set of the agents that take their tops, one mild agent for every good that is the top of a mild
agent. The other agents choose in the order of `rk`, and each takes its best relevant good that is still there, or nothing. -/
structure Start (P : State A G) (D : Finset A) (rk : A → ℕ) : Prop where
  top : ∀ z ∈ D, I.Mild z ∧ P z = {I.a z}
  one : ∀ z ∈ D, ∀ z' ∈ D, I.a z = I.a z' → z = z'
  all : ∀ i, I.Mild i → ∃ z ∈ D, I.a z = I.a i
  inj : Function.Injective rk
  /-- `P i` is empty or one relevant good that nobody took before; every better relevant good (every one if `P i` is empty) is taken before -/
  take : ∀ i, i ∉ D → (P i = ∅ ∨ ∃ g ∈ I.R i, P i = {g}) ∧
    (∀ g ∈ P i, ∀ j, j ∈ D ∨ rk j < rk i → j ≠ i → g ∉ P j) ∧
    ∀ g ∈ I.R i, I.val i (P i) < I.v i g → ∃ j, j ≠ i ∧ (j ∈ D ∨ rk j < rk i) ∧ P j = {g}

theorem start_exists : ∃ P D rk, I.Start P D rk := by
  classical
  rcases isEmpty_or_nonempty A with hA | hA
  · exact ⟨fun _ => ∅, ∅, fun _ => 0, by simp, by simp, fun i => hA.elim i, fun i => hA.elim i, fun i => hA.elim i⟩
  have : ∀ g : G, ∃ z : A, (∃ i, I.Mild i ∧ I.a i = g) → I.Mild z ∧ I.a z = g := fun g => by
    by_cases h : ∃ i, I.Mild i ∧ I.a i = g
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨hA.some, fun h' => absurd h' h⟩
  choose r hr using this
  let D : Finset A := univ.filter fun i => I.Mild i ∧ r (I.a i) = i
  have hD : ∀ i, i ∈ D ↔ I.Mild i ∧ r (I.a i) = i := fun i => by simp [D]
  let rk : A → ℕ := fun i => Fintype.equivFin A i
  have hrk : Function.Injective rk := fun i j e => (Fintype.equivFin A).injective (Fin.ext e)
  -- the agents choose one after another
  have key : ∀ n, ∃ P : State A G, (∀ z ∈ D, P z = {I.a z}) ∧ (∀ i, i ∉ D → n ≤ rk i → P i = ∅) ∧ ∀ i, i ∉ D → rk i < n →
      (P i = ∅ ∨ ∃ g ∈ I.R i, P i = {g}) ∧ (∀ g ∈ P i, ∀ j, j ∈ D ∨ rk j < rk i → j ≠ i → g ∉ P j) ∧
      ∀ g ∈ I.R i, I.val i (P i) < I.v i g → ∃ j, j ≠ i ∧ (j ∈ D ∨ rk j < rk i) ∧ P j = {g} := fun n => by
    induction n with
    | zero => exact ⟨fun i => if i ∈ D then {I.a i} else ∅, fun z hz => if_pos hz, fun i hi _ => if_neg hi, fun i _ hi => absurd hi (by omega)⟩
    | succ n ih =>
      obtain ⟨P, h1, h2, h3⟩ := ih
      by_cases hn : ∃ i, i ∉ D ∧ rk i = n
      swap
      · exact ⟨P, h1, fun i hi h' => h2 i hi (by omega), fun i hi h' => h3 i hi (lt_of_le_of_ne (by omega) fun e => hn ⟨i, hi, e⟩)⟩
      obtain ⟨i, hi, hin⟩ := hn
      have hPi := h2 i hi hin.ge
      -- a good that is taken is the holding of an agent that chose before `i`
      have htaken : ∀ g j, g ∈ P j → j ≠ i ∧ (j ∈ D ∨ rk j < rk i) ∧ P j = {g} := fun g j hg => by
        refine ⟨fun e => by rw [e, hPi] at hg; simp at hg, ?_⟩
        by_cases hj : j ∈ D
        · rw [h1 j hj, mem_singleton] at hg; exact ⟨.inl hj, by rw [h1 j hj, hg]⟩
        · have hlt : rk j < n := by
            by_contra h'; rw [h2 j hj (by omega)] at hg; simp at hg
          refine ⟨.inr (by omega), ?_⟩
          rcases (h3 j hj hlt).1 with e | ⟨g', -, e⟩ <;> rw [e] at hg ⊢
          · simp at hg
          · rw [mem_singleton.1 hg]
      by_cases hav : ((I.R i).filter fun g => ∀ j, g ∉ P j).Nonempty
      · obtain ⟨g, hg, hmax⟩ := exists_max_image _ (I.v i) hav
        simp only [mem_filter] at hg hmax
        have hne : ∀ j, (j ∈ D ∨ rk j < n + 1) → j ≠ i → Function.update P i {g} j = P j := fun j _ hj => Function.update_of_ne hj _ _
        refine ⟨Function.update P i {g}, fun z hz => ?_, fun j hj h' => ?_, fun j hj h' => ?_⟩
        · rw [Function.update_of_ne (fun e : z = i => hi (e ▸ hz))]; exact h1 z hz
        · rw [Function.update_of_ne (fun e => by rw [e] at h'; omega)]; exact h2 j hj (by omega)
        · by_cases hji : j = i
          · subst hji
            rw [Function.update_self]
            refine ⟨.inr ⟨g, hg.1, rfl⟩, fun g' hg' k _ hk => ?_, fun g' hg' hlt => ?_⟩
            · rw [mem_singleton.1 hg', Function.update_of_ne hk]; exact hg.2 k
            · rw [val_one] at hlt
              have : ∃ k, g' ∈ P k := by
                by_contra hc; push Not at hc
                exact absurd (hmax g' ⟨hg', hc⟩) (not_le.2 hlt)
              obtain ⟨k, hk⟩ := this
              obtain ⟨k1, k2, k3⟩ := htaken g' k hk
              exact ⟨k, k1, k2, by rw [Function.update_of_ne k1]; exact k3⟩
          · have hlt : rk j < n := lt_of_le_of_ne (by omega) fun e => hji (hrk (e.trans hin.symm))
            obtain ⟨k1, k2, k3⟩ := h3 j hj hlt
            have hk : ∀ k, (k ∈ D ∨ rk k < rk j) → k ≠ i := fun k hk e => by
              rcases hk with hk | hk
              · exact hi (e ▸ hk)
              · rw [e] at hk; omega
            rw [Function.update_of_ne hji]
            refine ⟨k1, fun g' hg' k hk' hkj => ?_, fun g' hg' hlt => ?_⟩
            · rw [Function.update_of_ne (hk k hk')]; exact k2 g' hg' k hk' hkj
            · obtain ⟨k, l1, l2, l3⟩ := k3 g' hg' hlt
              exact ⟨k, l1, l2, by rw [Function.update_of_ne (hk k l2)]; exact l3⟩
      · refine ⟨P, h1, fun j hj h' => h2 j hj (by omega), fun j hj h' => ?_⟩
        by_cases hji : j = i
        · subst hji
          refine ⟨.inl hPi, fun g hg => by rw [hPi] at hg; simp at hg, fun g hg _ => ?_⟩
          have : ∃ k, g ∈ P k := by
            by_contra hc; push Not at hc
            exact hav ⟨g, mem_filter.2 ⟨hg, hc⟩⟩
          obtain ⟨k, hk⟩ := this
          exact ⟨k, htaken g k hk⟩
        · exact h3 j hj (lt_of_le_of_ne (by omega) fun e => hji (hrk (e.trans hin.symm)))
  obtain ⟨P, h1, -, h3⟩ := key (Fintype.card A)
  refine ⟨P, D, rk, fun z hz => ⟨((hD z).1 hz).1, h1 z hz⟩, fun z hz z' hz' e => ?_, fun i hi => ?_, hrk, fun i hi => h3 i hi (Fin.is_lt _)⟩
  · rw [← ((hD z).1 hz).2, ← ((hD z').1 hz').2, e]
  · have := hr (I.a i) ⟨i, hi, rfl⟩
    exact ⟨r (I.a i), (hD _).2 ⟨this.1, by rw [this.2]⟩, this.2⟩
/-- Lemma 4.1(a) -/
theorem start_valid (P : State A G) (D : Finset A) (rk : A → ℕ) (h : I.Start P D rk) : I.Valid P := by
  have hone : ∀ i, P i = ∅ ∨ ∃ g ∈ I.R i, P i = {g} := fun i => by
    by_cases hi : i ∈ D
    · exact .inr ⟨_, I.aR i, (h.top i hi).2⟩
    · exact (h.take i hi).1
  refine ⟨⟨fun i => (hone i).imp id .inl, fun i j hij => disjoint_left.2 fun g hg hg' => ?_⟩, fun g ⟨i, hi⟩ => ?_, fun i j T _ hT hlt => ?_, fun i hi => ?_⟩
  · by_cases hi : i ∈ D <;> by_cases hj : j ∈ D
    · rw [(h.top i hi).2, mem_singleton] at hg
      rw [(h.top j hj).2, mem_singleton] at hg'
      exact hij (h.one i hi j hj (hg.symm.trans hg'))
    · exact (h.take j hj).2.1 g hg' i (.inl hi) hij hg
    · exact (h.take i hi).2.1 g hg j (.inl hj) hij.symm hg'
    · rcases lt_trichotomy (rk i) (rk j) with h' | h' | h'
      · exact (h.take j hj).2.1 g hg' i (.inr h') hij hg
      · exact hij (h.inj h')
      · exact (h.take i hi).2.1 g hg j (.inr h') hij.symm hg'
  · by_cases hD : i ∈ D
    · rw [(h.top i hD).2] at hi
      have := (I.claim_top i (h.top i hD).1 _ hi).2.2
      simp at this
    · obtain ⟨j, -, -, hj⟩ := (h.take i hD).2.2 g (mem_sdiff.1 (hi.1 (mem_singleton_self g))).1 (by have := hi.2.1; rwa [val_one] at this)
      exact ⟨j, hj⟩
  · have h1 := card_lt_card hlt
    have h2 := card_pos.2 (I.claim_ne j _ T hT)
    rcases hone i with e | ⟨g, -, e⟩ <;> rw [e] at h1 <;> simp only [card_empty, card_singleton] at h1 <;> omega
  · obtain ⟨z, hz, e⟩ := h.all i hi.1
    exact ⟨z, (h.top z hz).1, e, by rw [← e]; exact (h.top z hz).2⟩
/-- there is a valid state -/
theorem valid_exists : ∃ P, I.Valid P := let ⟨P, D, rk, h⟩ := I.start_exists; ⟨P, I.start_valid P D rk h⟩
/-- Lemma 4.1(b) -/
theorem finish_efx (P : State A G) (_hP : I.IsState P) (X : G → A) (hX : I.IsFinish P X) : EFX0G I.v X := by
  classical
  intro i j hij h hh
  by_contra hlt
  have hlt := not_le.1 hlt
  let B := (univ.filter fun g => X g = j).erase h
  have e : I.val i (B ∩ I.R i) = ∑ g ∈ B, I.v i g :=
    sum_subset inter_subset_left fun g h1 h2 => by
      by_contra h'
      exact h2 (mem_inter.2 ⟨h1, (I.pos_iff i g).1 (Nat.pos_of_ne_zero h')⟩)
  have h1 : I.val i (P i) ≤ ∑ g ∈ univ.filter (fun g => X g = i), I.v i g :=
    sum_le_sum_of_subset fun g hg => mem_filter.2 ⟨mem_univ g, hX.1 i g hg⟩
  obtain ⟨T, h2, h3⟩ := I.claim_in i (P i) (B ∩ I.R i)
    (fun g hg => mem_sdiff.2 ⟨(mem_inter.1 hg).2, fun h' => hij ((hX.1 i g h').symm.trans (mem_filter.1 (mem_erase.1 (mem_inter.1 hg).1).2).2)⟩)
    (by rw [e]; exact h1.trans_lt hlt)
  refine hX.2 j i T hij h3 ((h2.trans inter_subset_left).trans_ssubset (erase_ssubset (mem_filter.2 ⟨mem_univ h, hh⟩)))

end Core
end EFX.K4
