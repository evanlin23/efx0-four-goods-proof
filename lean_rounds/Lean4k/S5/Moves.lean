import Lean4k.Exch
import Lean4k.S4.L4_6
/-! # Several moves at the same time -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- `N i m B`: move `i` gives the new base `B` to the agent `m`. The goods of move `i` come from `Src i`. If the sources are disjoint and
every agent that loses a good gets a new base, then there is a new state. -/
theorem apply_moves {ι : Type} (P : State A G) (hP : I.IsState P) (N : ι → A → Finset G → Prop) (Src : ι → Finset G)
    (sub : ∀ i m B, N i m B → B ⊆ I.R m) (src : ∀ i m B, N i m B → B ⊆ Src i)
    (sd : ∀ i j m m' B B', N i m B → N j m' B' → i ≠ j → Disjoint (Src i) (Src j))
    (dj : ∀ i m m' B B', N i m B → N i m' B' → m ≠ m' → Disjoint B B')
    (uq : ∀ i j m B B', N i m B → N j m B' → B = B')
    (fr : ∀ i m B g x, N i m B → g ∈ B → g ∈ P x → ∃ j B', N j x B') :
    ∃ P' : State A G, I.IsState P' ∧ (∀ i m B, N i m B → P' m = B) ∧ ∀ m, (∀ i B, ¬ N i m B) → P' m = P m := by
  classical
  let P' : State A G := fun m => if h : ∃ B, ∃ i, N i m B then h.choose else P m
  have e1 : ∀ i m B, N i m B → P' m = B := fun i m B h => by
    have h' : ∃ B, ∃ i, N i m B := ⟨B, i, h⟩
    simp only [P', dif_pos h']
    obtain ⟨j, hj⟩ := h'.choose_spec
    exact uq j i m _ _ hj h
  have e2 : ∀ m, (∀ i B, ¬ N i m B) → P' m = P m := fun m h => by
    have h' : ¬ ∃ B, ∃ i, N i m B := fun ⟨B, i, hi⟩ => h i B hi
    simp only [P', dif_neg h']
  have cs : ∀ m, (∃ i, N i m (P' m)) ∨ ((∀ i B, ¬ N i m B) ∧ P' m = P m) := fun m => by
    by_cases h : ∃ i B, N i m B
    · obtain ⟨i, B, h⟩ := h; exact Or.inl ⟨i, by rw [e1 i m B h]; exact h⟩
    · push Not at h; exact Or.inr ⟨h, e2 m h⟩
  have half : ∀ m m' i, N i m (P' m) → (∀ i B, ¬ N i m' B) → P' m' = P m' → Disjoint (P' m) (P' m') := fun m m' i h h' e =>
    disjoint_left.2 fun g hg hg' => by
      rw [e] at hg'; obtain ⟨j, B', hj⟩ := fr i m _ g m' h hg hg'; exact h' j B' hj
  refine ⟨P', ⟨fun m => ?_, fun m m' hne => ?_⟩, e1, e2⟩
  · rcases cs m with ⟨i, h⟩ | ⟨_, e⟩
    · exact sub i m _ h
    · rw [e]; exact hP.sub m
  · rcases cs m with ⟨i, h⟩ | ⟨h, e⟩ <;> rcases cs m' with ⟨j, h'⟩ | ⟨h', e'⟩
    · by_cases hij : i = j
      · subst hij; exact dj i m m' _ _ h h' hne
      · exact disjoint_of_subset_left (src i m _ h) (disjoint_of_subset_right (src j m' _ h') (sd i j m m' _ _ h h' hij))
    · exact half m m' i h h' e'
    · exact (half m' m j h' h e).symm
    · rw [e, e']; exact hP.disj m m' hne

end Core
end EFX.K4
