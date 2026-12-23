import Lean4k.Exch
import Lean4k.S4.L4_6
import Lean4k.S5.L5_1
/-! # The kinds of new bases: admissible, and what happens to φ -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem low_a (i : A) (B : Finset G) (h : B = {I.a i}) : ¬ I.val i B < I.v i (I.a i) := by rw [h, val_single]; omega

theorem zt_facts' (P : State A G) (y : A) (hz : I.Zt P y) : ¬ I.InU P y ∧ ¬ I.InQ P y ∧ I.High P y ∧ I.phi y (P y) = 1 := by
  refine ⟨fun h => ?_, fun h => ?_, ⟨hz.1, by rw [hz.2, val_single]⟩, by rw [hz.2]; exact (I.phi_mild y hz.1).1⟩
  · exact I.low_a y _ hz.2 (I.inU_facts P y h).2.2.1.2
  · have := I.inQ_card P y h; rw [hz.2] at this; simp at this

/-- the three groups of kinds: φ does not fall; kind (iii); `y` falls by exactly 1 -/
theorem kind_cases (P P' : State A G) (hP : I.TT P) (y : A) (h : I.Kind P P' y) :
    I.Adm y (P' y) ∧ ((I.phi y (P y) ≤ I.phi y (P' y) ∧ ¬ I.Falls P P' y) ∨
      (I.InH P y ∧ ¬ I.Locked y ∧ P' y = {I.a y}) ∨
      (I.Falls P P' y ∧ I.phi y (P' y) = 0 ∧ ∃ m, I.Low P m ∧ I.a m = I.a y ∧ P' m = {I.a y})) := by
  have nf : I.phi y (P y) ≤ I.phi y (P' y) → ¬ I.Falls P P' y := by
    rintro hle ⟨hz, h⟩
    have h1 := (I.zt_facts' P y hz).2.2.2
    have h2 := I.phi_mild y hz.1
    rcases h with h | h <;> rw [h] at hle <;> omega
  rcases h with h | h | ⟨k, hq, hk, h⟩ | ⟨hH, hL, h⟩ | ⟨hs, h⟩ | ⟨m, hz, h, h1, h2, h3⟩ | ⟨m, hz, h, h1, h2, h3⟩ | ⟨k, hq, hk, h⟩
  · rw [h]; exact ⟨hP.adm y, Or.inl ⟨le_refl _, nf (by rw [h])⟩⟩
  · have hle : I.phi y (P y) ≤ I.phi y (P' y) := by
      by_cases hk : I.KEdge y (P y) (P' y)
      · exact (I.P2K y _ _ hk).ge
      · exact (I.P2 y _ _ (hP.adm y) h.1 hk).le
    exact ⟨I.edge_adm y _ _ (hP.adm y) h.1, Or.inl ⟨hle, nf hle⟩⟩
  · have := I.lemma4_4b y _ hq.1 k hk
    have hle : I.phi y (P y) ≤ I.phi y (P' y) := by rw [h]; exact this.2.1
    exact ⟨by rw [h]; exact this.1, Or.inl ⟨hle, nf hle⟩⟩
  · exact ⟨by rw [h]; exact Or.inr (Or.inl ⟨_, I.aR y, rfl⟩), Or.inr (Or.inl ⟨hH, hL, h⟩)⟩
  · have h2 := I.phi_mild y hs.1
    have hle : I.phi y (P y) ≤ I.phi y (P' y) := by rw [h, hs.2.2, h2.2.1, h2.2.2]
    exact ⟨by rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs.1, rfl⟩)))), Or.inl ⟨hle, nf hle⟩⟩
  · exact ⟨by rw [h]; exact Or.inr (Or.inl ⟨_, I.bR y, rfl⟩),
      Or.inr (Or.inr ⟨⟨hz, Or.inl h⟩, by rw [h]; exact (I.phi_mild y hz.1).2.1, m, h1, h2, h3⟩)⟩
  · exact ⟨by rw [h]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hz.1, rfl⟩)))),
      Or.inr (Or.inr ⟨⟨hz, Or.inr h⟩, by rw [h]; exact (I.phi_mild y hz.1).2.2, m, h1, h2, h3⟩)⟩
  · have := I.lemma4_4b y _ (by cases hq <;> assumption) k hk
    have hle : I.phi y (P y) ≤ I.phi y (P' y) := by rw [h]; exact this.2.1
    exact ⟨by rw [h]; exact this.1, Or.inl ⟨hle, nf hle⟩⟩

theorem inH_Q (P : State A G) (y : A) (h : I.InH P y) : I.InQ P y := by cases h <;> assumption

/-- a member of `Q` that is not locked has `a` outside its base -/
theorem a_not_mem (P : State A G) (y : A) (h : I.InQ P y) (hL : ¬ I.Locked y) : I.a y ∉ P y := ((I.tab_num y _ h).2.2.2.2.2.2 hL).2

/-- kind (iii): an edge with two goods at `{a_y}` meets the old base of `y` -/
theorem top_meets (P : State A G) (hP : I.IsState P) (y : A) (h : I.InQ P y) (hL : ¬ I.Locked y) (T : Finset G) (hT : I.IsEdge y {I.a y} T)
    (h2 : 2 ≤ T.card) : ¬ Disjoint T (P y) := by
  intro hd
  have h1 : T ∪ P y ⊆ (I.R y).erase (I.a y) := by
    intro g hg
    rcases mem_union.1 hg with hg | hg
    · exact mem_erase.2 ⟨fun e => disjoint_left.1 (I.edge_disj y hT) hg (by rw [e]; exact mem_singleton_self _), I.edge_sub y hT hg⟩
    · exact mem_erase.2 ⟨fun e => I.a_not_mem P y h hL (e ▸ hg), hP.sub y hg⟩
  have h3 := card_le_card h1
  rw [card_union_of_disjoint hd, card_erase_of_mem (I.aR y), I.inQ_card P y h] at h3
  have : (I.R y).card ≤ 4 := card_le_four
  omega

end Core
end EFX.K4
