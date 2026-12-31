import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Tactic
/-! # Section 6: walks along pointers, for any map `f` and any set `act` of agents that point -/
set_option autoImplicit false
open Finset
namespace EFX.K4
section
variable {A : Type} (f : A → A) (act : A → Prop)

/-- `x` **reaches** `y`: the pointers lead from `x` to `y`, or `x = y` -/
def WReach (x y : A) : Prop := ∃ n, (∀ i, i < n → act (f^[i] x)) ∧ f^[n] x = y
/-- the walk from `x` stops -/
def WStops (x : A) : Prop := ∃ n, (∀ i, i < n → act (f^[i] x)) ∧ ¬ act (f^[n] x)

variable {f act}
theorem WReach.refl (x : A) : WReach f act x x := ⟨0, by simp, rfl⟩
theorem WReach.step {x y : A} (h : WReach f act x y) (hy : act y) : WReach f act x (f y) := by
  obtain ⟨n, h1, rfl⟩ := h
  refine ⟨n + 1, fun i hi => ?_, Function.iterate_succ_apply' f n x⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  exacts [h1 i h, hy]
theorem WReach.trans {x y z : A} (h : WReach f act x y) (h' : WReach f act y z) : WReach f act x z := by
  obtain ⟨n, h1, rfl⟩ := h
  obtain ⟨m, h2, rfl⟩ := h'
  refine ⟨m + n, fun i hi => ?_, Function.iterate_add_apply f m n x⟩
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
theorem WReach.head {x y : A} (hx : act x) (h : WReach f act (f x) y) : WReach f act x y := ((WReach.refl x).step hx).trans h

/-- an agent that is not the last one of a walk that stops -/
theorem WReach.idx {x z : A} (n : ℕ) (hn : ¬ act (f^[n] x)) (h : WReach f act x z) : ∃ i, i ≤ n ∧ f^[i] x = z := by
  obtain ⟨m, h1, e⟩ := h
  exact ⟨m, by by_contra hc; exact hn (h1 n (by omega)), e⟩

theorem WReach.end {x y v : A} (h : WReach f act x v) (hv : ¬ act v) (h' : WReach f act x y) : WReach f act y v := by
  obtain ⟨n, h1, rfl⟩ := h
  obtain ⟨i, hi, rfl⟩ := h'.idx n hv
  refine ⟨n - i, fun j hj => ?_, ?_⟩
  · rw [← Function.iterate_add_apply]; exact h1 _ (by omega)
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]

theorem WStops.end {x : A} (h : WStops f act x) : ∃ v, WReach f act x v ∧ ¬ act v := by
  obtain ⟨n, h1, h2⟩ := h; exact ⟨_, ⟨n, h1, rfl⟩, h2⟩
theorem WReach.stops {x v : A} (h : WReach f act x v) (hv : ¬ act v) : WStops f act x := by
  obtain ⟨n, h1, rfl⟩ := h; exact ⟨n, h1, hv⟩

/-- a walk that stops does not return -/
theorem WStops.irr {x : A} (h : WStops f act x) (hx : act x) : ¬ WReach f act (f x) x := fun h' => by
  obtain ⟨n, _, h2⟩ := h
  obtain ⟨m, h3, h4⟩ := h'
  have e : Function.IsPeriodicPt f (m + 1) x := by
    show f^[m + 1] x = x
    rw [Function.iterate_succ_apply]; exact h4
  refine h2 ?_
  rw [← e.iterate_mod_apply n]
  have hlt : n % (m + 1) < m + 1 := Nat.mod_lt n (Nat.succ_pos m)
  generalize n % (m + 1) = q at hlt ⊢
  cases q with
  | zero => exact hx
  | succ k => rw [Function.iterate_succ_apply]; exact h3 k (by omega)

/-- one more agent `v` goes on: the old walks are still walks -/
theorem WReach.mono {f' : A → A} {act' : A → Prop} {v x y : A} (hv : ¬ act v) (hag : ∀ y, y ≠ v → f' y = f y ∧ (act' y ↔ act y))
    (h : WReach f act x y) : WReach f' act' x y := by
  obtain ⟨n, h1, rfl⟩ := h
  have key : ∀ i, i ≤ n → f'^[i] x = f^[i] x := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact (hag _ fun e => hv (e ▸ h1 i (by omega))).1
  refine ⟨n, fun i hi => ?_, key n le_rfl⟩
  rw [key i hi.le]
  exact (hag _ fun e => hv (e ▸ h1 i hi)).2.2 (h1 i hi)

/-- if the walk from the new next agent of `v` does not come to `v`, then the new walks stop as well -/
theorem WStops.add {f' : A → A} {act' : A → Prop} {v : A} (h : ∀ x, WStops f act x) (hv : ¬ act v)
    (hag : ∀ y, y ≠ v → f' y = f y ∧ (act' y ↔ act y)) (hav : act' v) (hr : ¬ WReach f act (f' v) v) (x : A) : WStops f' act' x := by
  have h1 : ∀ x, ¬ WReach f act x v → WStops f' act' x := fun x hx => by
    obtain ⟨e, h1, h2⟩ := (h x).end
    exact (h1.mono hv hag).stops fun h' => h2 ((hag e fun h => hx (h ▸ h1)).2.1 h')
  by_cases hx : WReach f act x v
  · obtain ⟨e, h2, h3⟩ := (h1 _ hr).end
    exact (((hx.mono hv hag).step hav).trans h2).stops h3
  · exact h1 x hx

/-- the agents of a walk that stops are different -/
theorem WStops.inj {x : A} (h : WStops f act x) (n : ℕ) (hn : ∀ i, i < n → act (f^[i] x)) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n)
    (e : f^[i] x = f^[j] x) : i = j := by
  have key : ∀ i j, i < j → j ≤ n → f^[i] x ≠ f^[j] x := fun i j hij hj e => by
    obtain ⟨v, h1, h2⟩ := h.end
    have hi := hn i (by omega)
    have h3 : WReach f act x (f^[i] x) := ⟨i, fun k hk => hn k (by omega), rfl⟩
    refine ((h1.end h2 h3).stops h2).irr hi ⟨j - i - 1, fun k hk => ?_, ?_⟩
    · rw [← Function.iterate_succ_apply' f i x, ← Function.iterate_add_apply]; exact hn _ (by omega)
    · rw [← Function.iterate_succ_apply' f i x, ← Function.iterate_add_apply, e]; congr 1; omega
  rcases lt_trichotomy i j with h' | h' | h'
  exacts [absurd e (key i j h' hj), h', absurd e.symm (key j i h' hi)]
/-- if two agents reach each other and the walk stops, they are equal -/
theorem WReach.antisymm {x y : A} (h : WReach f act x y) (h' : WReach f act y x) (hs : WStops f act x) : x = y := by
  by_contra hne
  obtain ⟨n, h1, h2⟩ := h
  cases n with
  | zero => exact hne h2
  | succ n =>
    have hx : act x := h1 0 (by omega)
    have h3 : WReach f act (f x) y := ⟨n, fun i hi => by rw [← Function.iterate_succ_apply]; exact h1 _ (by omega), h2⟩
    exact hs.irr hx (h3.trans h')
/-- a walk that does not stop comes to a ring: `y, f y, …, f^[n] y` are different, all of them point, and `f^[n]  y` points to `y` -/
theorem ring_of_not_stops [Fintype A] {x : A} (h : ¬ WStops f act x) :
    ∃ y n, WReach f act x y ∧ (∀ i, act (f^[i] y)) ∧ f^[n + 1] y = y ∧ ∀ i j, i ≤ n → j ≤ n → f^[i] y = f^[j] y → i = j := by
  classical
  have ha : ∀ n, act (f^[n] x) := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih => by_contra hn; exact h ⟨n, ih, hn⟩
  obtain ⟨p, q, hpq, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => f^[n] x
  have hr : ∃ p k, f^[k + 1] (f^[p] x) = f^[p] x := by
    rcases lt_or_gt_of_ne hpq with h' | h'
    · exact ⟨p, q - p - 1, by rw [← Function.iterate_add_apply, show q - p - 1 + 1 + p = q by omega]; exact e.symm⟩
    · exact ⟨q, p - q - 1, by rw [← Function.iterate_add_apply, show p - q - 1 + 1 + q = p by omega]; exact e⟩
  obtain ⟨p, hk⟩ := hr
  have h1 := Nat.find_spec hk
  have h2 := fun k => Nat.find_min (H := hk) (m := k)
  generalize Nat.find hk = n at h1 h2
  have key : ∀ i j, i < j → j ≤ n → f^[i] (f^[p] x) ≠ f^[j] (f^[p] x) := fun i j hij hj e => by
    refine h2 (n - j + i) (by omega) ?_
    rw [show n - j + i + 1 = (n + 1 - j) + i by omega, Function.iterate_add_apply, e, ← Function.iterate_add_apply, show n + 1 - j + j = n + 1 by omega]
    exact h1
  refine ⟨f^[p] x, n, ⟨p, fun i _ => ha i, rfl⟩, fun i => by rw [← Function.iterate_add_apply]; exact ha _, h1, fun i j hi hj e => ?_⟩
  rcases lt_trichotomy i j with h' | h' | h'
  exacts [absurd e (key i j h' hj), h', absurd e.symm (key j i h' hi)]
/-- if `x` reaches `v` and `v` does not point, then every walk from `x` is a part of the walk to `v` -/
theorem WReach.linear {x y z : A} (h : WReach f act x y) (h' : WReach f act x z) : WReach f act y z ∨ WReach f act z y := by
  obtain ⟨n, h1, rfl⟩ := h
  obtain ⟨m, h2, rfl⟩ := h'
  have key : ∀ n m, n ≤ m → (∀ i, i < m → act (f^[i] x)) → WReach f act (f^[n] x) (f^[m] x) := fun n m h h2 =>
    ⟨m - n, fun i hi => by rw [← Function.iterate_add_apply]; exact h2 _ (by omega), by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
  rcases le_total n m with h | h
  exacts [.inl (key n m h h2), .inr (key m n h h1)]
end
end EFX.K4
