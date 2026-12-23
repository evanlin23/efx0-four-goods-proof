import Lean4k.Core
/-! # Lemma 1.1 (reduction to critical agents) -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- every agent is critical: no good is worth at least all the other goods together -/
def Critical {A G : Type} [Fintype G] [DecidableEq G] (v : A → G → ℕ) : Prop :=
  ∀ i g, 0 < v i g → v i g < ∑ h ∈ univ.erase g, v i h

/-- at most four goods have positive value -/
def AtMost4 {A G : Type} [Fintype G] (v : A → G → ℕ) : Prop := ∀ i, (univ.filter fun g => 0 < v i g).card ≤ 4

/-- one step of the reduction: agent `i₀` takes `M` (at most one good) and values the rest at most as much -/
theorem reduce_step {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (v : A → G → ℕ) (i₀ : A) (M : Finset G)
    (hM : M.card ≤ 1) (hv : ∑ g ∈ univ \ M, v i₀ g ≤ ∑ g ∈ M, v i₀ g)
    (X' : {g // g ∉ M} → {j // j ≠ i₀}) (hX' : EFX0G (fun (i : {j // j ≠ i₀}) (g : {g // g ∉ M}) => v i g) X') :
    ∃ X : G → A, EFX0G v X ∧ ∀ g (h : g ∉ M), X g = X' ⟨g, h⟩ := by
  let X : G → A := fun g => if h : g ∈ M then i₀ else X' ⟨g, h⟩
  have hX1 : ∀ g ∈ M, X g = i₀ := fun g h => dif_pos h
  have hX2 : ∀ g (h : g ∉ M), X g = X' ⟨g, h⟩ := fun g h => dif_neg h
  have hX0 : ∀ g, X g = i₀ ↔ g ∈ M := by
    intro g
    by_cases h : g ∈ M
    · simp [h, hX1 g h]
    · rw [hX2 g h]; simp [h, (X' ⟨g, h⟩).2]
  have hf0 : (univ.filter fun g => X g = i₀) = M := by ext g; simp [hX0]
  have hfj : ∀ j : {j // j ≠ i₀}, (univ.filter fun g => X g = j) = (univ.filter fun g => X' g = j).map (Function.Embedding.subtype _) := by
    intro j; ext g
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · intro h
      have hg : g ∉ M := fun hg => j.2 (h.symm.trans (hX1 g hg))
      exact ⟨hg, Subtype.ext ((hX2 g hg).symm.trans h)⟩
    · rintro ⟨hg, h⟩; rw [hX2 g hg, h]
  refine ⟨X, fun i j hij h hh => ?_, hX2⟩
  by_cases hi : i = i₀
  · subst hi
    rw [hf0]
    refine le_trans (sum_le_sum_of_subset fun g hg => ?_) hv
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hg
    exact mem_sdiff.2 ⟨mem_univ _, fun hgM => hij ((hX1 g hgM).symm.trans hg.2)⟩
  · by_cases hj : j = i₀
    · subst hj
      have : (univ.filter fun g => X g = j).erase h = ∅ := by
        rw [← card_eq_zero, card_erase_of_mem (by simp [hh]), hf0]; omega
      rw [this]; simp
    · have hhM : h ∉ M := fun h' => hj (hh.symm.trans (hX1 h h'))
      have := hX' ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Subtype.val e)) ⟨h, hhM⟩ (Subtype.ext ((hX2 h hhM).symm.trans hh))
      rw [hfj ⟨i, hi⟩, hfj ⟨j, hj⟩, sum_map]
      have he : ((univ.filter fun g => X' g = ⟨j, hj⟩).map (Function.Embedding.subtype _)).erase h =
          ((univ.filter fun g => X' g = ⟨j, hj⟩).erase ⟨h, hhM⟩).map (Function.Embedding.subtype _) := by
        rw [map_erase]; rfl
      rw [he, sum_map]
      exact this

/-- if not every agent is critical and values some good, there is an agent that can be served and deleted -/
theorem exists_step {A G : Type} [Fintype G] [DecidableEq G] (v : A → G → ℕ) (hc : ¬ (Critical v ∧ ∀ i, ∃ g, 0 < v i g)) :
    ∃ (i₀ : A) (M : Finset G), M.card ≤ 1 ∧ ∑ g ∈ univ \ M, v i₀ g ≤ ∑ g ∈ M, v i₀ g := by
  by_cases h : ∀ i, ∃ g, 0 < v i g
  · have hc' : ¬ Critical v := fun h' => hc ⟨h', h⟩
    unfold Critical at hc'
    push Not at hc'
    obtain ⟨i, g, _, hg⟩ := hc'
    refine ⟨i, {g}, by simp, ?_⟩
    rw [sum_singleton, sdiff_singleton_eq_erase]; exact hg
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, ∅, by simp, ?_⟩
    rw [sum_eq_zero fun g _ => Nat.le_zero.1 (hi g)]; exact Nat.zero_le _

/-- **Lemma 1.1.** If the theorem holds when every agent is critical and values some good, it holds. -/
theorem lemma1_1
    (H : ∀ (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (v : A → G → ℕ),
      AtMost4 v → Critical v → (∀ i, ∃ g, 0 < v i g) → ∃ X : G → A, EFX0G v X)
    (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (v : A → G → ℕ)
    (h4 : AtMost4 v) : ∃ X : G → A, EFX0G v X := by
  suffices ∀ (n : ℕ) (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (v : A → G → ℕ),
      Fintype.card A = n → AtMost4 v → ∃ X : G → A, EFX0G v X from this _ A G v rfl h4
  intro n
  induction n with
  | zero =>
    intro A G _ _ _ _ _ v hn _
    have := Fintype.card_pos (α := A); omega
  | succ n ih =>
    intro A G _ _ _ _ _ v hn h4
    by_cases hc : Critical v ∧ ∀ i, ∃ g, 0 < v i g
    · exact H A G v h4 hc.1 hc.2
    obtain ⟨i₀, M, hM, hv⟩ := exists_step v hc
    by_cases hA : Nonempty {j // j ≠ i₀}
    · have hcard : Fintype.card {j // j ≠ i₀} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      obtain ⟨X', hX'⟩ := ih {j // j ≠ i₀} {g // g ∉ M} (fun i g => v i g) hcard (fun i => by
        refine le_trans ?_ (h4 i)
        rw [← card_map (Function.Embedding.subtype _)]
        refine card_le_card fun g hg => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hg ⊢
        obtain ⟨x, hx, rfl⟩ := hg; exact hx)
      obtain ⟨X, hX, _⟩ := reduce_step v i₀ M hM hv X' hX'
      exact ⟨X, hX⟩
    · refine ⟨fun _ => i₀, fun i j hij => ?_⟩
      have : ∀ x : A, x = i₀ := fun x => by by_contra h; exact hA ⟨x, h⟩
      exact absurd ((this i).trans (this j).symm) hij

end EFX.K4
