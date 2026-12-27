import Lean4k.Exchanges.Runs
import Mathlib.Dynamics.PeriodicPts.Defs
/-! # Exchanges: how to make a run, walks in general, and loose edges (Lemma 4.5) -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-! ### Walks: the sequence `x, f x, f (f x), …`, which goes on as long as the agents satisfy `act` -/

theorem walk_dich {A : Type} (f : A → A) (act : A → Prop) (x : A) :
    (∃ n, (∀ i, i < n → act (f^[i] x)) ∧ ¬ act (f^[n] x)) ∨ ∀ i, act (f^[i] x) := by
  classical
  by_cases h : ∃ n, ¬ act (f^[n] x)
  · exact Or.inl ⟨Nat.find h, fun i hi => not_not.1 (Nat.find_min h hi), Nat.find_spec h⟩
  · push Not at h; exact Or.inr h

/-- the agents of a walk that stops are different -/
theorem walk_inj {A : Type} (f : A → A) (act : A → Prop) (x : A) (n : ℕ) (h : ∀ i, i < n → act (f^[i] x)) (hn : ¬ act (f^[n] x)) :
    ∀ i j, i < n + 1 → j < n + 1 → f^[i] x = f^[j] x → i = j := by
  have key : ∀ i j, i < j → j ≤ n → f^[i] x ≠ f^[j] x := fun i j hij hj e => by
    have : f^[n] x = f^[(n - j) + i] x := by
      rw [Function.iterate_add_apply, e, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
    exact hn (this ▸ h _ (by omega))
  intro i j hi hj e
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  exacts [absurd e (key i j h' (by omega)), h', absurd e.symm (key j i h' (by omega))]

/-- a walk that does not stop comes to a cycle -/
theorem walk_cycle {A : Type} [Finite A] (f : A → A) (x : A) :
    ∃ m r, 0 < r ∧ f^[r] (f^[m] x) = f^[m] x ∧ ∀ i j, i < r → j < r → f^[i] (f^[m] x) = f^[j] (f^[m] x) → i = j := by
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => f^[k] x
  have : ∃ m k, 0 < k ∧ f^[k] (f^[m] x) = f^[m] x := by
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j - i, by omega, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact he.symm⟩
    · exact ⟨j, i - j, by omega, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h.le]; exact he⟩
  obtain ⟨m, k, hk, e⟩ := this
  refine ⟨m, Function.minimalPeriod f (f^[m] x), Function.IsPeriodicPt.minimalPeriod_pos hk e, Function.isPeriodicPt_minimalPeriod _ _, ?_⟩
  intro i j hi hj e
  exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hi) (Set.mem_Iio.2 hj) e

variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- how an agent can receive a set, (R2) without the new state -/
def Recv (P : State A G) (cl : Prop) (r : ℕ) (y : ℕ → A) (H : ℕ → Finset G) (j : ℕ) : Prop :=
  I.IsEdge (y j) (P (y j)) (H j) ∨ (I.Leader P (y j) ∧ (H j = {I.b (y j)} ∨ H j = I.K (y j))) ∨
    (I.Pair P (y j) ∧ H j = {I.tq P (y j)} ∧ (∃ i, i < r ∧ Gives cl r i j ∧ I.E P (y j) ⊆ P (y i) ∪ J P) ∧
      ∃ k ∈ P (y j), ∀ l, Gives cl r j l → k ∉ H l)

/-- the state after a run exists -/
theorem Run.exists {P : State A G} {s : A → A} {cl : Prop} {r : ℕ} {y : ℕ → A} {H : ℕ → Finset G} (pos : 0 < r) (two : cl → 2 ≤ r)
    (inj : ∀ i j, i < r → j < r → y i = y j → i = j) (first : ¬ cl → H 0 ⊆ J P) (last : ¬ cl → I.Free P (y (r - 1)))
    (frz : ∀ i j, i < r → Gives cl r i j → I.Frozen P (y i) → y j = s (y i) ∧ H j = P (y i))
    (free : ∀ i j, i < r → Gives cl r i j → I.Free P (y i) → H j ⊆ P (y i) ∪ J P)
    (disj : ∀ i j, i < r → j < r → i ≠ j → Disjoint (H i) (H j)) (recv : ∀ j, j < r → I.Recv P cl r y H j)
    (r3 : ∀ i j, i < r → Gives cl r i j → (H j).card = 3 → ∀ z T, z ≠ y i → I.IsEdge z (P z) T → ¬ T ⊂ H j)
    (r3o : ¬ cl → ∀ z T, I.IsEdge z (P z) T → ¬ T ⊂ H 0)
    (r4 : ∀ j, j < r → I.Leader P (y j) → H j = {I.b (y j)} → (∀ i, i < r → ¬ I.K (y j) ⊂ H i) ∧
      ∃ k ∈ I.K (y j), k ∈ J P ∨ ∃ o, k ∈ P o ∧ (P o).card ≤ 2) : ∃ P', I.Run P s cl r y H P' := by
  classical
  have h1 : ∀ j, ∃ B, j < r → (I.RFull P (fun _ => B) (y j) (H j) ∨ I.RFall P (fun _ => B) (y j) (H j) ∨
      (I.Pair P (y j) ∧ H j = {I.tq P (y j)} ∧ (∃ i, i < r ∧ Gives cl r i j ∧ I.E P (y j) ⊆ P (y i) ∪ J P) ∧
        ∃ k ∈ P (y j), (∀ l, Gives cl r j l → k ∉ H l) ∧ B = {I.tq P (y j), k})) := fun j => by
    by_cases hj : j < r
    · rcases recv j hj with h | h | ⟨h1, h2, h3, k, h4, h5⟩
      · exact ⟨H j, fun _ => Or.inl ⟨h, rfl⟩⟩
      · exact ⟨H j, fun _ => Or.inr (Or.inl ⟨h.1, h.2, rfl⟩)⟩
      · exact ⟨_, fun _ => Or.inr (Or.inr ⟨h1, h2, h3, k, h4, h5, rfl⟩)⟩
    · exact ⟨∅, fun h => absurd h hj⟩
  choose B hB using h1
  let P' : State A G := fun x => if h : ∃ j, j < r ∧ y j = x then B h.choose else P x
  have e1 : ∀ j, j < r → P' (y j) = B j := fun j hj => by
    have h : ∃ j', j' < r ∧ y j' = y j := ⟨j, hj, rfl⟩
    have := inj _ _ h.choose_spec.1 hj h.choose_spec.2
    simp only [P', dif_pos h, this]
  refine ⟨P', pos, two, inj, fun x hx => dif_neg (by push Not; exact hx), first, last, frz, free, disj, fun j hj => ?_, r3, r3o, r4⟩
  unfold RFull RFall at *
  rw [e1 j hj]; exact hB j hj

section
variable {I} {P : State A G} {s : A → A}

theorem Soft.edge_K {j : A} (h : I.Soft P j) : I.IsEdge j (P j) (I.K j) := (h.edge _).2 (Or.inr rfl)

/-- a run along a walk of frozen agents: `x` receives the edge `T`, and then the agents pass on their bases -/
theorem frozen_run (hP : I.Maximal P) (hs : I.Succ P s) (x : A) (T : Finset G) (r : ℕ) (hr : 0 < r) (cl : Prop)
    (inj : ∀ i j, i < r → j < r → s^[i] x = s^[j] x → i = j) (hf : ∀ i, i + 1 < r → I.Frozen P (s^[i] x)) (hE : I.IsEdge x (P x) T)
    (hc : cl → 2 ≤ r ∧ I.Frozen P (s^[r - 1] x) ∧ s^[r] x = x ∧ T = P (s^[r - 1] x))
    (ho : ¬ cl → I.Free P (s^[r - 1] x) ∧ T ⊆ J P ∧ ∀ z T', I.IsEdge z (P z) T' → ¬ T' ⊂ T) :
    ∃ P', I.Run P s cl r (fun i => s^[i] x) (fun i => if i = 0 then T else P (s^[i - 1] x)) P' := by
  have st := hP.valid.toIsState
  have lastF : ∀ i, Gives cl r i 0 → i = r - 1 ∧ cl := fun i h => by
    rcases h with h | h
    exacts [by omega, ⟨by omega, h.1⟩]
  have full : ∀ j, j < r → I.IsEdge (s^[j] x) (P (s^[j] x)) (if j = 0 then T else P (s^[j - 1] x)) := fun j hj => by
    cases j with
    | zero => exact hE
    | succ j =>
      obtain ⟨g, hg, hn⟩ := hf j hj
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, Function.iterate_succ_apply', hg]
      exact (hs _ g hg hn).1
  have giv : ∀ i j, i < r → Gives cl r i j → I.Frozen P (s^[i] x) ∧ s^[j] x = s (s^[i] x) ∧ (if j = 0 then T else P (s^[j - 1] x)) = P (s^[i] x) := by
    rintro i j hi (⟨rfl, h⟩ | ⟨h, h1, rfl⟩)
    · exact ⟨hf i h, Function.iterate_succ_apply' s i x, by simp⟩
    · have h' := hc h
      obtain rfl : i = r - 1 := by omega
      refine ⟨h'.2.1, ?_, by simpa using h'.2.2.2⟩
      rw [← Function.iterate_succ_apply' s, Nat.succ_eq_add_one, h1, h'.2.2.1]; rfl
  refine Run.exists I hr (fun h => (hc h).1) inj (fun h => by simpa using (ho h).2.1) (fun h => (ho h).1)
    (fun i j hi h _ => (giv i j hi h).2) (fun i j hi h h' => absurd (giv i j hi h).1 h') (fun i j hi hj hij => ?_) (fun j hj => Or.inl (full j hj))
    (fun i j hi h h3 => ?_) (fun h z T' hz => by simpa using (ho h).2.2 z T' hz) (fun j hj hl e => ?_)
  · have aux : ∀ j, j + 1 < r → Disjoint T (P (s^[j] x)) := fun j hj => by
      by_cases h : cl
      · rw [(hc h).2.2.2]; exact st.disj _ _ fun e => by have := inj _ _ (by omega) (by omega) e; omega
      · exact disjoint_left.2 fun g hg hg' => (mem_J P g).1 ((ho h).2.1 hg) _ hg'
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · simpa using aux j hj
    · simpa using (aux i hi).symm
    · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact st.disj _ _ fun e => by have := inj _ _ (by omega) (by omega) e; omega
  · have h' := giv i j hi h
    rw [h'.2.2, h'.1.card] at h3; omega
  · have := full j hj
    rw [e] at this; exact absurd this (hl.no_need _)

/-- a walk of frozen agents ends at a free agent -/
theorem frozen_walk (hP : I.Maximal P) (hs : I.Succ P s) (x : A) :
    ∃ n, (∀ i, i < n → I.Frozen P (s^[i] x)) ∧ I.Free P (s^[n] x) := by
  refine (walk_dich s (I.Frozen P) x).resolve_right fun hall => ?_
  obtain ⟨m, r, hr, e, inj⟩ := walk_cycle s x
  have hf : ∀ i, I.Frozen P (s^[i] (s^[m] x)) := fun i => by rw [← Function.iterate_add_apply]; exact hall _
  obtain ⟨g, hg, hn⟩ := hf (r - 1)
  have hE := (hs _ g hg hn).1
  rw [← Function.iterate_succ_apply' s, Nat.succ_eq_add_one, Nat.sub_add_cancel hr, e] at hE
  have h2 : 2 ≤ r := by
    by_contra h
    obtain rfl : r = 1 := by omega
    exact disjoint_left.1 (I.edge_disj _ hE) (mem_singleton_self g) (by simp only [Nat.sub_self, Function.iterate_zero, id] at hg; rw [hg]; simp)
  obtain ⟨P', R⟩ := frozen_run hP hs (s^[m] x) {g} r hr True inj (fun i _ => hf i) hE (fun _ => ⟨h2, hf _, e, hg.symm⟩) (fun h => absurd trivial h)
  have hr3 := (R.frozen_falls hP hs 0 hr (hf 0))
  have h0 := ((R.main hP hs).2.2 0 hr).2
  have : I.IsEdge (s^[m] x) (P (s^[m] x)) {g} := hE
  exact hr3.1.no_need g this

/-- **loose edges** -/
theorem loose_edges (hP : I.Maximal P) (hs : I.Succ P s) (x : A) (T : Finset G) (hE : I.IsEdge x (P x) T) (hT : T ⊆ J P) :
    (I.Soft P x ∧ T = I.K x) ∨ ∃ j, I.Soft P j ∧ I.K j ⊂ T := by
  classical
  obtain ⟨T₀, h0, hmin⟩ := exists_min_image ((T.powerset).filter fun T' => ∃ z, I.IsEdge z (P z) T') card ⟨T, by simp; exact ⟨x, hE⟩⟩
  simp only [mem_filter, mem_powerset] at h0 hmin
  have hno : ∀ z T', I.IsEdge z (P z) T' → ¬ T' ⊂ T₀ := fun z T' hz hss => by
    have := hmin T' ⟨hss.1.trans h0.1, z, hz⟩; have := card_lt_card hss; omega
  have key : ∀ y, I.IsEdge y (P y) T₀ → I.Soft P y ∧ T₀ = I.K y := fun y hy => by
    obtain ⟨n, hn, hn'⟩ := frozen_walk hP hs y
    obtain ⟨P', R⟩ := frozen_run hP hs y T₀ (n + 1) (by omega) False (walk_inj s (I.Frozen P) y n hn hn') (fun i hi => hn i (by omega)) hy
      (fun h => h.elim) (fun _ => ⟨hn', h0.1.trans hT, hno⟩)
    refine R.two_goods hP hs 0 (by omega) hy ?_
    show 2 ≤ T₀.card
    by_contra hc
    have h1 := card_pos.2 (I.edge_nonempty _ _ _ hy)
    obtain ⟨g, hg⟩ := card_eq_one.1 (by omega : T₀.card = 1)
    exact hP.valid.v1 g (hT (h0.1 (by rw [hg]; exact mem_singleton_self g))) ⟨y, hg ▸ hy⟩
  by_cases e : T₀ = T
  · exact Or.inl (e ▸ key x (e ▸ hE))
  · obtain ⟨y, hy⟩ := h0.2
    have := key y hy
    exact Or.inr ⟨y, this.1, this.2 ▸ lt_of_le_of_ne h0.1 e⟩
end

end Core
end EFX.K4
