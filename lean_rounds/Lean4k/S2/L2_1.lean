import Lean4k.S2.L2_2
/-! # Lemma 2.1: a valid split is an EFX₀ allocation -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- a valid split is an EFX₀ allocation -/
theorem split_efx (P : State A G) (X : G → A) (hX : ∀ i, ∀ g ∈ P i, X g = i)
    (hs : ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ univ.filter fun g => X g = i) : EFX0G I.v X := by
  intro i j hij h hh
  by_contra hcon
  push Not at hcon
  have hsub : P i ⊆ univ.filter fun g => X g = i := fun g hg => by simp [hX i g hg]
  have h1 := I.val_mono i hsub
  set S := ((univ.filter fun g => X g = j).erase h).filter fun g => g ∈ I.R i with hS
  have h2 : I.val i S = ∑ g ∈ (univ.filter fun g => X g = j).erase h, I.v i g := by
    unfold val
    rw [hS, sum_filter]
    refine sum_congr rfl fun g _ => ?_
    split_ifs with hg
    · rfl
    · have := (not_congr (I.pos_iff i g)).2 hg; omega
  have hd : Disjoint S (P i) := by
    rw [disjoint_left]
    intro g hg hg'
    simp only [hS, mem_filter, mem_erase, mem_univ, true_and] at hg
    exact hij ((hX i g hg').symm.trans hg.1.2)
  have h3 : I.val i (univ.filter fun g => X g = i) = ∑ g ∈ univ.filter (fun g => X g = i), I.v i g := rfl
  obtain ⟨T, hT, he⟩ := I.exists_edge i (P i) S hd (by omega)
  refine hs j i T (Ne.symm hij) he ?_
  have hT' : T ⊆ (univ.filter fun g => X g = j).erase h := hT.trans (filter_subset _ _)
  exact lt_of_le_of_lt hT' (erase_ssubset (by simp [hh]))

/-- **Lemma 2.1.** -/
theorem lemma2_1 (P : State A G) (_ : I.IsState P) (h : I.HasSplit P) : ∃ X : G → A, EFX0G I.v X := by
  obtain ⟨X, hX, _, hs⟩ := h
  exact ⟨X, I.split_efx P X hX hs⟩

end Core
end EFX.K4
