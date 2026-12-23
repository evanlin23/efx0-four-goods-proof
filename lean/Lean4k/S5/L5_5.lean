import Lean4k.Exch
import Lean4k.S4.L4_6
import Lean4k.S4.L4_3
import Lean4k.S5.L5_2
/-! # 5.5: the map s -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the step at which `q` enters `H` -/
def InHn (P : State A G) : ℕ → A → Prop
  | 0, q => I.InQ P q ∧ ∃ x, ¬ I.InQ P x ∧ I.Hard P x (P q)
  | n+1, q => I.InQ P q ∧ ∃ q', InHn P n q' ∧ P q = I.E P q'

theorem inH_of_n (P : State A G) (n : ℕ) : ∀ q, I.InHn P n q → I.InH P q := by
  induction n with
  | zero => rintro q ⟨h, x, hx, hh⟩; exact .base q x h hx hh
  | succ n ih => rintro q ⟨h, q', hq, e⟩; exact .step q q' h (ih q' hq) e

theorem inH_n (P : State A G) (q : A) (h : I.InH P q) : ∃ n, I.InHn P n q := by
  induction h with
  | base q x h hx hh => exact ⟨0, h, x, hx, hh⟩
  | step q q' h _ e ih => obtain ⟨n, hn⟩ := ih; exact ⟨n+1, h, q', hn, e⟩

/-- if every agent of S has an option then the map `s` can be chosen -/
theorem frame_of_cover (P : State A G) (hP : I.Max2 P) (C : A → Option A) (σ : A → Option (Arc A G)) (h : I.PCover P C σ)
    (hall : ∀ o, I.InS P o → (σ o).isSome) : ∃ F : I.Frame P C, F.σ = σ := by
  classical
  obtain ⟨n1, hn1⟩ := I.exists_ruleS P
  let rk : A → ℕ := fun q => if h : ∃ n, I.InHn P n q then Nat.find h else 0
  have hrk : ∀ q n, I.InHn P n q → rk q ≤ n := fun q n h => by
    have h' : ∃ n, I.InHn P n q := ⟨n, h⟩
    simp only [rk, dif_pos h']; exact Nat.find_min' h' h
  have hrk' : ∀ q, I.InH P q → I.InHn P (rk q) q := fun q h => by
    have h' := I.inH_n P q h
    simp only [rk, dif_pos h']; exact Nat.find_spec h'
  have hn2 : ∀ q, ∃ x, I.InH P q → (¬ I.InQ P x ∧ I.Hard P x (P q)) ∨ (I.InH P x ∧ P q = I.E P x ∧ rk x < rk q) := by
    intro q
    by_cases hq : I.InH P q
    · have h1 := hrk' q hq
      cases hr : rk q with
      | zero => rw [hr] at h1; obtain ⟨_, x, hx⟩ := h1; exact ⟨x, fun _ => Or.inl hx⟩
      | succ n =>
        rw [hr] at h1; obtain ⟨_, x, hx, e⟩ := h1
        exact ⟨x, fun _ => Or.inr ⟨I.inH_of_n P n x hx, e, Nat.lt_succ_of_le (hrk x n hx)⟩⟩
    · exact ⟨q, fun h => absurd h hq⟩
  choose n2 hn2 using hn2
  refine ⟨{ σ := σ, nx := fun y => if I.InH P y then n2 y else n1 y, rk := rk, cov := h, all := hall, frz := ?_, hh := ?_ }, rfl⟩
  · intro y g hy hg
    have : ¬ I.InH P y := fun hH => by
      have := I.inQ_card P y (by cases hH <;> assumption); rw [hy] at this; simp at this
    simp only [if_neg this]; exact hn1 y g hy hg
  · intro q hq
    simp only [if_pos hq]; exact hn2 q hq

/-- the soft edge of a landing lies in the zone, or contains the cost -/
theorem landing_sub (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsLanding P y α) :
    I.K α.x ⊆ I.zone P y ∨ α.D ⊆ I.K α.x := by
  obtain ⟨hs, _, hT, ⟨_, _, hJ, hD⟩ | ⟨q, hq, hch, ⟨h, hh, g, hg, hK, hD⟩ | ⟨hK, g, hg, hD, _⟩⟩⟩ := h
  · right; rw [hD]; exact sdiff_subset
  · right; rw [hD, hK]; simp
  · left; rw [hK]; intro x hx
    exact (I.mem_zone P y x).2 ⟨q, (I.desc_cend P hP y).trans (I.path_desc P _ _ hch q (List.mem_of_getLast? hq)).1, hx⟩

/-- no two agents of S land on the same soft agent -/
theorem landing_inj (P : State A G) (hP : I.Max2 P) (C : A → Option A) (F : I.Frame P C) (o o' : A) (α α' : Arc A G)
    (h : F.σ o = some α) (h' : F.σ o' = some α') (hl : I.IsLanding P o α) (hl' : I.IsLanding P o' α') (he : α.x = α'.x) : o = o' := by
  by_contra hne
  have ho := (F.cov.ok o α h).1
  have ho' := (F.cov.ok o' α' h').1
  have hz := I.zone_disj P hP o o' (Or.inl ho) (Or.inl ho') hne
  have c := I.landing_cost P hP o (Or.inl ho) α hl
  have c' := I.landing_cost P hP o' (Or.inl ho') α' hl'
  have n := I.cost_nonempty P hP o ho α (Or.inr hl)
  have n' := I.cost_nonempty P hP o' ho' α' (Or.inr hl')
  obtain ⟨x, hx⟩ := c.2.2.2
  obtain ⟨x', hx'⟩ := c'.2.2.2
  rw [hl.2.2.1, mem_inter] at hx
  rw [hl'.2.2.1, ← he, mem_inter] at hx'
  rcases I.landing_sub P hP o (Or.inl ho) α hl with hs | hs
  · exact disjoint_left.1 hz (hs hx'.1) hx'.2
  obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.2 n
  have hgJ := c.1 hg
  have h3 : ({x, x', g} : Finset G) ⊆ I.K α.x := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [hx.1, hx'.1, hs hg]
  have := card_le_card h3
  rw [I.K_card α.x hl.1.1.1, card_insert_of_notMem, card_pair] at this
  · omega
  · rintro rfl; exact disjoint_left.1 (I.zone_disj_J P o') hx'.2 hgJ
  · simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => disjoint_left.1 hz hx.2 (e ▸ hx'.2), fun e => disjoint_left.1 (I.zone_disj_J P o) hx.2 (e ▸ hgJ)⟩

end Core
end EFX.K4
