import Lean4k.States.Basic
/-!
# Commits and the key: the definitions (Definition 5.1)

A commit system is a map `C`: `C m = some (x, e)` means that the commit `(m, x, e)` belongs to the system. So different commits have different
agents `m`.
-/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- `(m, x, e)` is a **commit** -/
def IsCommit (P : State A G) (m x : A) (e : G) : Prop :=
  (I.Lazy P m ∨ I.Pair P m) ∧ e ∈ J P ∧ x ≠ m ∧ I.IsEdge x (P x) (insert e (P m)) ∧
  (∀ y T, y ≠ m → I.IsEdge y (P y) T → ¬ T ⊂ insert e (P m)) ∧ (I.Pair P m → ¬ I.Leader P x)

/-- `C` is a **commit system** -/
structure CSys (P : State A G) (C : A → Option (A × G)) : Prop where
  com : ∀ m x e, C m = some (x, e) → I.IsCommit P m x e
  inj : ∀ m m' x x' e e', m ≠ m' → C m = some (x, e) → C m' = some (x', e') → e ≠ e'

/-- the number of commits of `C` -/
def nC (C : A → Option (A × G)) : ℕ := (univ.filter fun m => (C m).isSome).card

open Classical in
/-- `γ`: the largest size of a commit system -/
noncomputable def gam (P : State A G) : ℕ := (univ.filter fun C => I.CSys P C).sup nC

open Classical in
/-- `Λ`: the number of lazy agents -/
noncomputable def Lam (P : State A G) : ℕ := (univ.filter fun i => I.Lazy P i).card

/-- the **key** `(Σ, γ, −Λ)` of `P'` is larger than the key of `P` -/
def KeyLt (P P' : State A G) : Prop :=
  I.Sig P < I.Sig P' ∨ (I.Sig P = I.Sig P' ∧ (I.gam P < I.gam P' ∨ (I.gam P = I.gam P' ∧ I.Lam P' < I.Lam P)))

/-- `P'` is an **improvement** of `P`: a regular state with a larger key -/
def Improves (P P' : State A G) : Prop := I.Regular P' ∧ I.KeyLt P P'

/-- `s 0, …, s k` are obtained by `k` improvements from a regular state -/
def IsRounds (k : ℕ) (s : ℕ → State A G) : Prop := I.Regular (s 0) ∧ ∀ i, i < k → I.Improves (s i) (s (i + 1))

/-- a regular state with the largest key -/
structure Optimal (P : State A G) : Prop where
  reg : I.Regular P
  max : ∀ P', I.Regular P' → ¬ I.KeyLt P P'

end Core
end EFX.K4
