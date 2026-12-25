import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Lean4k.Model
/-!
# Reduction: critical instances with named goods

`Core A G` is an instance as it is after the reduction: every agent is critical, different sets of its goods have different values, and
its goods are named. For an agent with three goods we put `d i = c i`; so `{a, b, c, d}` is the set of valued goods in both cases.
-/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- a critical instance with distinct subset sums and named goods `a > b > c > d` (`d = c` for rank 3) -/
structure Core (A G : Type) [DecidableEq G] where
  v : A → G → ℕ
  a : A → G
  b : A → G
  c : A → G
  d : A → G
  rel : ∀ i g, 0 < v i g ↔ g = a i ∨ g = b i ∨ g = c i ∨ g = d i
  hab : ∀ i, v i (b i) < v i (a i)
  hbc : ∀ i, v i (c i) < v i (b i)
  hcd : ∀ i, d i ≠ c i → v i (d i) < v i (c i)
  crit : ∀ i, v i (a i) < ∑ g ∈ {b i, c i, d i}, v i g
  inj : ∀ i (S T : Finset G), S ⊆ {a i, b i, c i, d i} → T ⊆ {a i, b i, c i, d i} →
    ∑ g ∈ S, v i g = ∑ g ∈ T, v i g → S = T

/-- strong EFX₀ for an owner map, values given by agent -/
def EFX0G {A G : Type} [Fintype G] [DecidableEq A] [DecidableEq G] (v : A → G → ℕ) (X : G → A) : Prop :=
  ∀ i j, i ≠ j → ∀ h, X h = j → ∑ g ∈ (univ.filter fun g => X g = j).erase h, v i g ≤ ∑ g ∈ univ.filter (fun g => X g = i), v i g

/-- the sum of the model is a `Finset` sum -/
theorem finSum_eq : ∀ (k : ℕ) (f : Fin k → ℕ), EFX.finSum k f = ∑ i, f i
  | 0, _ => by simp [EFX.finSum]
  | k+1, f => by rw [EFX.finSum, finSum_eq k, Fin.sum_univ_castSucc]

end EFX.K4
