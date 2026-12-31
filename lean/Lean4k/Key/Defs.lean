import Lean4k.States.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
/-!
# Trades, full agents, and the improvements of Table 1: the definitions for the bound (frozen)

Definition 5.3 (trades), Definition 6.1 (full systems), and the improvements that Algorithm 1 makes. The algorithm works on pairs `(P, F)` of a
valid state and a full system.
-/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- (T2): the agent `x` receives the set `S` from `y`, gives the set `H`, and its new holding is `B`. It receives in full, by half, or it falls. -/
def Receives (P : State A G) (y x : A) (S H B : Finset G) : Prop :=
  (I.Claim x (P x) S ∧ B = S) ∨
  (I.Middle P x ∧ S = {I.key P x} ∧ I.E P x ⊆ P y ∪ J P ∧ ∃ p ∈ P x, p ∉ H ∧ B = {I.key P x, p}) ∨
  (I.Leader P x ∧ (S = {I.b x} ∨ S = I.K x) ∧ B = S)

/-- a **trade** (Definition 5.3) that leads from `P` to `P'`. The ring is the cycle `σ`: each of its agents `y` gives the set `S y` to the next agent
`σ y`. The agents of the trade are those with `σ y ≠ y`. -/
structure Trade (P : State A G) (σ : Equiv.Perm A) (S : A → Finset G) (P' : State A G) : Prop where
  ring : σ.IsCycle
  /-- (T1), a frozen agent gives its good to an agent that wants it, and to a low agent with this top if there is one -/
  frozen : ∀ y, σ y ≠ y → I.Frozen P y → S y = P y ∧ I.Claim (σ y) (P (σ y)) (P y) ∧
    ((∃ i, I.Low P i ∧ P y = {I.a i}) → I.Low P (σ y) ∧ P y = {I.a (σ y)})
  /-- (T1), any other agent gives goods from its holding and leftover goods -/
  free : ∀ y, σ y ≠ y → ¬ I.Frozen P y → S y ⊆ P y ∪ J P
  /-- (T1), the sets that are given are pairwise disjoint -/
  disj : ∀ y z, σ y ≠ y → σ z ≠ z → y ≠ z → Disjoint (S y) (S z)
  /-- (T2) -/
  recv : ∀ y, σ y ≠ y → I.Receives P y (σ y) (S y) (S (σ y)) (P' (σ y))
  /-- (T3) -/
  clean : ∀ y, σ y ≠ y → (S y).card = 3 → I.Clean P y (S y)
  /-- (T4) -/
  fall : ∀ x, σ x ≠ x → I.Leader P x → P' x = {I.b x} → (∀ y, σ y ≠ y → ¬ I.K x ⊂ S y) ∧ ∀ i, ¬ I.K x ⊂ P i
  /-- the other agents keep their holdings -/
  rest : ∀ x, σ x = x → P' x = P x

/-- `F m = some (x, T)` means that `m` is full with the blocker `x` and the offer `T` -/
abbrev Sys (A G : Type) := A → Option (A × Finset G)

/-- a **full system** (Definition 6.1) -/
structure FullSys (P : State A G) (F : Sys A G) : Prop where
  kind : ∀ m x T, F m = some (x, T) → I.Lazy P m ∨ I.Middle P m
  ne : ∀ m x T, F m = some (x, T) → x ≠ m
  claim : ∀ m x T, F m = some (x, T) → I.Claim x (P x) T
  /-- (F1) -/
  offer : ∀ m x T, F m = some (x, T) → T = P m ∨ ∃ e ∈ J P, T = insert e (P m)
  clean : ∀ m x T, F m = some (x, T) → I.Clean P m T
  disj : ∀ m m' x x' T T', m ≠ m' → F m = some (x, T) → F m' = some (x', T') → Disjoint T T'
  /-- (F2) -/
  lazy : ∀ m x T, F m = some (x, T) → I.Lazy P m → T.card = 3
  middle : ∀ m x T, F m = some (x, T) → I.Middle P m → ¬ I.Leader P x ∧ (I.Middle P x → (F x).isSome)

/-- the number of full agents -/
def nF (F : Sys A G) : ℕ := (univ.filter fun m => (F m).isSome).card
open Classical in
/-- the number of lazy agents -/
noncomputable def nL (P : State A G) : ℕ := (univ.filter fun i => I.Lazy P i).card

/-- a **configuration** of the algorithm: a state and a system of full agents -/
abbrev Conf (A G : Type) := State A G × Sys A G
/-- the state is valid, and the system is a full system -/
def Good (C : Conf A G) : Prop := I.Valid C.1 ∧ I.FullSys C.1 C.2

/-- the measure (total score, number of full agents, minus the number of lazy agents) of `C'` is larger than that of `C` -/
def MeasLt (C C' : Conf A G) : Prop :=
  I.tot C.1 < I.tot C'.1 ∨ (I.tot C.1 = I.tot C'.1 ∧ (nF C.2 < nF C'.2 ∨ (nF C.2 = nF C'.2 ∧ I.nL C'.1 < I.nL C.1)))

/-- the changes of Table 1. If the total score rises, then no agent is full afterwards. Otherwise the full agents stay full. -/
inductive Change : Conf A G → Conf A G → Prop
  /-- Row 1: one agent alone changes its holding -/
  | own (P : State A G) (F : Sys A G) (m : A) (T : Finset G) : ¬ I.Frozen P m → T ⊆ P m ∪ J P → I.Hold m T → I.score m (P m) < I.score m T →
      I.Clean P m T → Change (P, F) (Function.update P m T, fun _ => none)
  /-- Rows 2 to 7, if the total score rises: a trade -/
  | raise (P P' : State A G) (F : Sys A G) (σ : Equiv.Perm A) (S : A → Finset G) : I.Trade P σ S P' → I.tot P < I.tot P' →
      Change (P, F) (P', fun _ => none)
  /-- Row 6, if the total score stays the same: a trade after which there are fewer lazy agents -/
  | lead (P P' : State A G) (F : Sys A G) (σ : Equiv.Perm A) (S : A → Finset G) : I.Trade P σ S P' → I.tot P = I.tot P' → I.nL P' < I.nL P →
      Change (P, F) (P', F)
  /-- Row 7, if the total score stays the same: a trade after which the agent `f` becomes full -/
  | spare (P P' : State A G) (F : Sys A G) (σ : Equiv.Perm A) (S : A → Finset G) (f x : A) (T : Finset G) : I.Trade P σ S P' → I.tot P = I.tot P' →
      F f = none → Change (P, F) (P', Function.update F f (some (x, T)))
  /-- Row 8: the state stays the same, and the middle agent `v` becomes full -/
  | full (P : State A G) (F : Sys A G) (v x : A) (T : Finset G) : I.Middle P v → F v = none → Change (P, F) (P, Function.update F v (some (x, T)))

/-- an **improvement**: a change of Table 1 to a valid state with a full system, with a larger measure -/
def Improves (C C' : Conf A G) : Prop := I.Change C C' ∧ I.Good C' ∧ I.MeasLt C C'

/-- `s 0, …, s k` are obtained by `k` improvements from a valid state with a full system -/
def IsRun (k : ℕ) (s : ℕ → Conf A G) : Prop := I.Good (s 0) ∧ ∀ i, i < k → I.Improves (s i) (s (i + 1))

end Core
end EFX.K4
