import Lean4k.States.Kinds
import Lean4k.Key.Defs
import Mathlib.GroupTheory.Perm.List
/-! # Section 5: a trade from a list of agents

`y 0, …, y n` are the agents of the ring in their order. -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- a cyclic order of the different agents `y 0, …, y n` with `n ≥ 1` -/
theorem ring_exists (n : ℕ) (hn : 1 ≤ n) (y : ℕ → A) (hy : ∀ i j, i ≤ n → j ≤ n → y i = y j → i = j) :
    ∃ σ : Equiv.Perm A, σ.IsCycle ∧ (∀ i, i < n → σ (y i) = y (i + 1)) ∧ σ (y n) = y 0 ∧ ∀ z, σ z ≠ z ↔ ∃ i, i ≤ n ∧ z = y i := by
  let l : List A := (List.range (n + 1)).map y
  have hlen : l.length = n + 1 := by simp [l]
  have hget : ∀ i (h : i < l.length), l[i] = y i := fun i h => by simp [l]
  have hnd : l.Nodup := by
    refine List.Nodup.map_on (fun i hi j hj e => hy i j ?_ ?_ e) List.nodup_range
    · have := List.mem_range.1 hi; omega
    · have := List.mem_range.1 hj; omega
  have happ : ∀ i, i ≤ n → l.formPerm (y i) = y ((i + 1) % (n + 1)) := fun i hi => by
    have := List.formPerm_apply_getElem l hnd i (by omega)
    rw [hget, hget] at this; simpa [hlen] using this
  have hsup : ∀ z, l.formPerm z ≠ z ↔ ∃ i, i ≤ n ∧ z = y i := fun z => by
    rw [← Equiv.Perm.mem_support, List.support_formPerm_of_nodup l hnd fun x h => by rw [h] at hlen; simp at hlen; omega]
    simp only [l, List.mem_toFinset, List.mem_map, List.mem_range]
    exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, by omega, h2.symm⟩, fun ⟨i, h1, h2⟩ => ⟨i, by omega, h2.symm⟩⟩
  have hpow : ∀ i, i ≤ n → (l.formPerm ^ i) (y 0) = y i := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), happ i (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨l.formPerm, ⟨y 0, (hsup _).2 ⟨0, by omega, rfl⟩, fun w hw => ?_⟩, fun i hi => ?_, ?_, hsup⟩
  · obtain ⟨i, hi, rfl⟩ := (hsup w).1 hw
    exact ⟨i, by rw [zpow_natCast]; exact hpow i hi⟩
  · rw [happ i hi.le, Nat.mod_eq_of_lt (by omega)]
  · rw [happ n le_rfl, Nat.mod_self]

/-- the best good of a set of relevant goods of `i` -/
def pick (I : Core A G) (i : A) (S : Finset G) : G := if I.a i ∈ S then I.a i else if I.b i ∈ S then I.b i else if I.c i ∈ S then I.c i else I.d i
theorem pick_mem (i : A) (S : Finset G) (h : ∃ g ∈ S, g ∈ I.R i) : I.pick i S ∈ S := by
  obtain ⟨g, h1, h2⟩ := h
  unfold pick
  rcases (I.mem_R i g).1 h2 with rfl | rfl | rfl | rfl <;> split_ifs <;> assumption
open Classical in
/-- the new holding of `x` if it receives `S` and gives `H` -/
noncomputable def newHold (P : State A G) (x : A) (S H : Finset G) : Finset G :=
  if ¬ I.Claim x (P x) S ∧ I.Middle P x then {I.key P x, I.pick x (P x \ H)} else S
theorem receives_new (P : State A G) (y x : A) (S H : Finset G) (h : ∃ B, I.Receives P y x S H B) : I.Receives P y x S H (I.newHold P x S H) := by
  classical
  unfold newHold
  by_cases hc : I.Claim x (P x) S
  · rw [if_neg fun h => h.1 hc]; exact .inl ⟨hc, rfl⟩
  · obtain ⟨B, h | ⟨h1, h2, h3, p, h4, h5, h6⟩ | ⟨h1, h2, h3⟩⟩ := h
    · exact absurd h.1 hc
    · rw [if_pos ⟨hc, h1⟩]
      have := mem_sdiff.1 (I.pick_mem x (P x \ H) ⟨p, mem_sdiff.2 ⟨h4, h5⟩, h1.1 h4⟩)
      exact .inr (.inl ⟨h1, h2, h3, _, this.1, this.2, rfl⟩)
    · rw [if_neg fun h => (Leader.not h1).2.1 h.2]; exact .inr (.inr ⟨h1, h2, rfl⟩)
/-- the new state of a trade -/
noncomputable def newState (P : State A G) (σ : Equiv.Perm A) (S : A → Finset G) : State A G :=
  fun x => if σ x = x then P x else I.newHold P x (S (σ.symm x)) (S x)

/-- the new state of a trade exists: (T1), (T2) and (T3) for the gifts, and (T4) for the leaders that receive `{b}` -/
theorem trade_exists (P : State A G) (n : ℕ) (hn : 1 ≤ n) (y : ℕ → A) (hy : ∀ i j, i ≤ n → j ≤ n → y i = y j → i = j) (S : A → Finset G)
    (nxt : ℕ → A) (hnxt : ∀ i, nxt i = if i = n then y 0 else y (i + 1))
    (h1 : ∀ i, i ≤ n → I.Frozen P (y i) → S (y i) = P (y i) ∧ I.Claim (nxt i) (P (nxt i)) (P (y i)) ∧
      ((∃ j, I.Low P j ∧ P (y i) = {I.a j}) → I.Low P (nxt i) ∧ P (y i) = {I.a (nxt i)}))
    (h1' : ∀ i, i ≤ n → ¬ I.Frozen P (y i) → S (y i) ⊆ P (y i) ∪ J P)
    (hd : ∀ i j, i ≤ n → j ≤ n → i ≠ j → Disjoint (S (y i)) (S (y j)))
    (h2 : ∀ i, i ≤ n → ∃ B, I.Receives P (y i) (nxt i) (S (y i)) (S (nxt i)) B)
    (h3 : ∀ i, i ≤ n → (S (y i)).card = 3 → I.Clean P (y i) (S (y i)))
    (h4 : ∀ i, i ≤ n → I.Leader P (nxt i) → S (y i) = {I.b (nxt i)} →
      (∀ j, j ≤ n → ¬ I.K (nxt i) ⊂ S (y j)) ∧ ∀ j, ¬ I.K (nxt i) ⊂ P j) :
    ∃ σ, I.Trade P σ S (I.newState P σ S) ∧ (∀ i, i ≤ n → σ (y i) = nxt i) ∧ ∀ z, σ z ≠ z ↔ ∃ i, i ≤ n ∧ z = y i := by
  classical
  obtain ⟨σ, hc, h5, h6, h7⟩ := ring_exists n hn y hy
  have hσ : ∀ i, i ≤ n → σ (y i) = nxt i := fun i hi => by
    rw [hnxt]; split_ifs with h
    · rw [h, h6]
    · exact h5 i (by omega)
  have hB := fun i hi => I.receives_new P (y i) (nxt i) (S (y i)) (S (nxt i)) (h2 i hi)
  have hidx : ∀ z, ∃ i, σ z ≠ z → i ≤ n ∧ z = y i := fun z => by
    by_cases h : σ z ≠ z
    · obtain ⟨i, hi⟩ := (h7 z).1 h; exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose idx hidx using hidx
  let P' := I.newState P σ S
  have hne : ∀ z, σ z ≠ z → σ (σ z) ≠ σ z := fun z hz h => hz (σ.injective h)
  have hP' : ∀ z, σ z ≠ z → P' (σ z) = I.newHold P (σ z) (S z) (S (σ z)) := fun z hz => by
    simp only [P', newState, if_neg (hne z hz), Equiv.symm_apply_apply]
  -- the statements about `y i` are statements about the agents of the ring
  have key : ∀ z, σ z ≠ z → idx z ≤ n ∧ z = y (idx z) ∧ σ z = nxt (idx z) := fun z hz => by
    obtain ⟨h1, h2⟩ := hidx z hz
    exact ⟨h1, h2, by rw [← hσ _ h1, ← h2]⟩
  refine ⟨σ, ⟨hc, fun z hz hf => ?_, fun z hz hf => ?_, fun z w hz hw hzw => ?_, fun z hz => ?_, fun z hz h => ?_, fun x hx hl hb => ?_,
    fun x hx => if_pos hx⟩, hσ, h7⟩
  · obtain ⟨k1, k2, k3⟩ := key z hz
    rw [k3]; have := h1 _ k1 (k2 ▸ hf); rwa [← k2] at this
  · obtain ⟨k1, k2, k3⟩ := key z hz
    have := h1' _ k1 (k2 ▸ hf); rwa [← k2] at this
  · obtain ⟨k1, k2, k3⟩ := key z hz
    obtain ⟨l1, l2, l3⟩ := key w hw
    have := hd _ _ k1 l1 fun e => hzw (by rw [k2, l2, e]); rwa [← k2, ← l2] at this
  · obtain ⟨k1, k2, k3⟩ := key z hz
    have := hB _ k1; rw [← k2, ← k3] at this; have h' := hP' z hz; simp only [P'] at h'; rw [h']; exact this
  · obtain ⟨k1, k2, k3⟩ := key z hz
    have := h3 _ k1 (k2 ▸ h); rwa [← k2] at this
  · have hz : σ (σ.symm x) ≠ σ.symm x := fun h => hx (by rw [Equiv.apply_symm_apply] at h; exact σ.symm.injective (by simpa using h))
    obtain ⟨k1, k2, k3⟩ := key _ hz
    have hBx := hB _ k1
    rw [Equiv.apply_symm_apply] at k3
    rw [← k3, ← k2] at hBx
    have e : I.newHold P x (S (σ.symm x)) (S x) = {I.b x} := by rw [← hb]; simp [newState, hx]
    rw [e] at hBx
    have hS : S (σ.symm x) = {I.b x} := by
      rcases hBx with ⟨_, e⟩ | ⟨hm, _⟩ | ⟨_, _, e⟩
      · exact e.symm
      · exact absurd hm (Leader.not hl).2.1
      · exact e.symm
    have := h4 _ k1 (k3 ▸ hl) (by rw [← k2, ← k3, hS])
    rw [← k3] at this
    refine ⟨fun w hw => ?_, this.2⟩
    obtain ⟨l1, l2, l3⟩ := key w hw
    have := this.1 _ l1; rwa [← l2] at this

end Core
end EFX.K4
