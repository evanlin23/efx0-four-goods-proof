import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Lean4k.Model
/-!
# Reduced instances (the assumptions of Section 2.3, frozen)

`Core A G` is an instance as it is after the reduction (Lemma 3.1): every agent has exactly four relevant goods `a, b, c, d` in decreasing order
of value, each of them is worth less than the other three together, and different sets of relevant goods have different values.
-/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- a reduced instance with the agents `A` and the goods `G` -/
structure Core (A G : Type) [DecidableEq G] where
  v : A → G → ℕ
  a : A → G
  b : A → G
  c : A → G
  d : A → G
  /-- the relevant goods -/
  rel : ∀ i g, 0 < v i g ↔ g = a i ∨ g = b i ∨ g = c i ∨ g = d i
  hab : ∀ i, v i (b i) < v i (a i)
  hbc : ∀ i, v i (c i) < v i (b i)
  hcd : ∀ i, v i (d i) < v i (c i)
  /-- the agent is balanced -/
  bal : ∀ i, v i (a i) < v i (b i) + v i (c i) + v i (d i)
  /-- different sets of relevant goods have different values -/
  inj : ∀ i (S T : Finset G), S ⊆ {a i, b i, c i, d i} → T ⊆ {a i, b i, c i, d i} →
    ∑ g ∈ S, v i g = ∑ g ∈ T, v i g → S = T

/-- EFX₀ for an owner map, values given by agent -/
def EFX0G {A G : Type} [Fintype G] [DecidableEq A] [DecidableEq G] (v : A → G → ℕ) (X : G → A) : Prop :=
  ∀ i j, i ≠ j → ∀ h, X h = j → ∑ g ∈ (univ.filter fun g => X g = j).erase h, v i g ≤ ∑ g ∈ univ.filter (fun g => X g = i), v i g

/-- the sum of the model is a `Finset` sum -/
theorem finSum_eq : ∀ (k : ℕ) (f : Fin k → ℕ), EFX.finSum k f = ∑ i, f i
  | 0, _ => by simp [EFX.finSum]
  | k+1, f => by rw [EFX.finSum, finSum_eq k, Fin.sum_univ_castSucc]

end EFX.K4
