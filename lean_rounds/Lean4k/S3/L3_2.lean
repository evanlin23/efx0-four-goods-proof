import Lean4k.S2.L2_3
/-! # Lemma 3.2: the exchange rule -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- goods of `J` and of the bases of free agents are not needed -/
theorem loose_not_needed (P : State A G) (hP : I.Valid P) (g : G) (h : g ∈ J P ∨ ∃ i, I.Free P i ∧ g ∈ P i) : ¬ I.Needed P g := by
  rcases h with h | ⟨i, hi, hg⟩
  · exact hP.v1 g h
  · by_cases h2 : 2 ≤ (P i).card
    · exact hP.v2 i h2 g hg
    · intro hn
      have h1 : (P i).card = 1 := by have := card_pos.2 ⟨g, hg⟩; omega
      obtain ⟨x, hx⟩ := card_eq_one.1 h1
      rw [hx, mem_singleton] at hg
      subst hg
      exact hi ⟨g, hx, hn⟩

theorem mem_J (P : State A G) (g : G) : g ∈ J P ↔ ∀ i, g ∉ P i := by simp [J]

/-- **Lemma 3.2.** -/
theorem lemma3_2 (P P' : State A G) (hP : I.Valid P) (hS : I.IsState P') (ha : ∀ i, I.Adm i (P i)) (ha' : ∀ i, I.Adm i (P' i))
    (hphi : ∀ i, I.phi i (P i) ≤ I.phi i (P' i))
    (hJ : ∀ g ∈ J P', g ∈ J P ∨ ∃ i, I.Free P i ∧ g ∈ P i)
    (h2 : ∀ i, P' i ≠ P i → 2 ≤ (P' i).card → ∀ g ∈ P' i, g ∈ J P ∨ ∃ j, I.Free P j ∧ g ∈ P j)
    (h3 : ∀ i j T, i ≠ j → P' i ≠ P i → 3 ≤ (P' i).card → I.IsEdge j (P' j) T → ¬ T ⊂ P' i) : I.Valid P' := by
  have old : ∀ g, I.Needed P' g → I.Needed P g := fun g ⟨i, hi⟩ => ⟨i, I.P3need i _ _ (ha i) (ha' i) (hphi i) g hi⟩
  have v2 : ∀ i, 2 ≤ (P' i).card → ∀ g ∈ P' i, ¬ I.Needed P' g := by
    intro i hc g hg hn
    by_cases he : P' i = P i
    · rw [he] at hc hg; exact hP.v2 i hc g hg (old g hn)
    · exact I.loose_not_needed P hP g (h2 i he hc g hg) (old g hn)
  refine ⟨hS, fun g hg hn => I.loose_not_needed P hP g (hJ g hg) (old g hn), v2, fun i j T hij hT hss => ?_⟩
  by_cases he : P' i = P i
  · rw [he] at hss
    obtain ⟨T', hT', hE⟩ := I.P3edge j _ _ (ha j) (ha' j) (hphi j) T hT
      (disjoint_of_subset_left hss.1 (hP.disj i j hij))
    exact hP.v3 i j T' hij hE (lt_of_le_of_lt hT' hss)
  · by_cases hc : 3 ≤ (P' i).card
    · exact h3 i j T hij he hc hT hss
    · have h1 := card_lt_card hss
      have h0 := card_pos.2 (I.edge_nonempty j _ T hT)
      obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
      exact v2 i (by omega) g (hss.1 (mem_singleton_self g)) ⟨j, hT⟩

end Core
end EFX.K4
