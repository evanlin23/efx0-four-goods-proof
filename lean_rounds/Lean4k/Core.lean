import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
/-!
# Definitions of §§1, 2: critical instances, classes of agents, states, edges, admissible bases, the scale φ

`Core A G` is an instance as it is after the reductions 1.1 and 1.2: every agent is critical and has distinct subset sums, and its
goods are named. For an agent of rank 3 we put `d i = c i`; so `{a, b, c, d}` is the set of valued goods in both cases, and `K i = {c i}` there.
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

variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]

/-- a state gives every agent a base -/
abbrev State (A G : Type) := A → Finset G

namespace Core
variable (I : Core A G)

/-- the goods of positive value -/
def R (i : A) : Finset G := {I.a i, I.b i, I.c i, I.d i}
/-- the value of a set of goods -/
def val (i : A) (S : Finset G) : ℕ := ∑ g ∈ S, I.v i g
/-- `K_i = {c_i, d_i}` -/
def K (i : A) : Finset G := {I.c i, I.d i}
/-- `{b, c, d}`: the edge `T_x` of a light agent at `{a_x}` -/
def T3 (i : A) : Finset G := {I.b i, I.c i, I.d i}

def Rank3 (i : A) : Prop := I.d i = I.c i
def Mild (i : A) : Prop := ¬ I.Rank3 i ∧ I.v i (I.b i) < I.v i (I.c i) + I.v i (I.d i) ∧ I.v i (I.c i) + I.v i (I.d i) < I.v i (I.a i)
def Severe (i : A) : Prop := ¬ I.Rank3 i ∧ I.v i (I.b i) < I.v i (I.c i) + I.v i (I.d i) ∧ I.v i (I.a i) < I.v i (I.c i) + I.v i (I.d i)
def ClassH (i : A) : Prop := ¬ I.Rank3 i ∧ I.v i (I.c i) + I.v i (I.d i) < I.v i (I.b i)
def Light (i : A) : Prop := ¬ I.Rank3 i ∧ I.v i (I.b i) + I.v i (I.c i) < I.v i (I.a i)
def Locked (i : A) : Prop := ¬ I.Rank3 i ∧ I.v i (I.a i) < I.v i (I.b i) + I.v i (I.d i) ∧
  I.v i (I.a i) + I.v i (I.d i) < I.v i (I.b i) + I.v i (I.c i)

/-- `T` is an edge of `i` at the base `B`: inclusion-minimal in `R_i ∖ B` with value above that of `B` -/
def IsEdge (i : A) (B T : Finset G) : Prop :=
  T ⊆ I.R i \ B ∧ I.val i B < I.val i T ∧ ∀ T', T' ⊂ T → I.val i T' ≤ I.val i B

def AbsSafe (i : A) (B : Finset G) : Prop := I.val i (I.R i \ B) ≤ I.val i B

/-- the admissible bases -/
def Adm (i : A) (B : Finset G) : Prop :=
  B = ∅ ∨ (∃ g ∈ I.R i, B = {g}) ∨ (B ⊆ I.R i ∧ I.AbsSafe i B) ∨
  (B ⊆ I.T3 i ∧ B.card = 2 ∧ I.v i (I.a i) < I.val i B) ∨ (I.Mild i ∧ B = I.K i) ∨ (I.Locked i ∧ B = {I.a i, I.d i})

/-- the rows of the table of 2.2: the live admissible bases with two goods that are not lazy. The edge is always `R_i ∖ B`. -/
def Tab (i : A) (B : Finset G) : Prop :=
  ¬ I.Rank3 i ∧ ¬ I.AbsSafe i B ∧
  ((¬ I.Locked i ∧ B ⊆ I.T3 i ∧ B.card = 2 ∧ I.v i (I.a i) < I.val i B) ∨
   (I.Locked i ∧ B = {I.b i, I.d i}) ∨
   (I.Locked i ∧ B = {I.c i, I.d i} ∧ I.v i (I.a i) < I.v i (I.c i) + I.v i (I.d i)) ∨
   (I.Locked i ∧ B = {I.a i, I.d i}))

open Classical in
/-- the top `t` of the edge `E = R_i ∖ B` in the table -/
noncomputable def topE (i : A) (B : Finset G) : G := if B = {I.a i, I.d i} then I.b i else I.a i

open Classical in
noncomputable def piv (i : A) (B : Finset G) : ℤ :=
  if I.Locked i ∧ B = {I.a i, I.d i} then (I.v i (I.b i) + I.v i (I.d i) : ℤ) else I.val i B

open Classical in
/-- the raw scale: for a mild agent `φ({b}) = φ({c,d}) = 0`, `φ({a}) = 1`; otherwise strictly increasing in `π`. Its values are not bounded. -/
noncomputable def phi0 (i : A) (B : Finset G) : ℤ :=
  if I.Mild i then
    if B = {I.b i} ∨ B = I.K i then 0
    else if I.piv i B < I.v i (I.a i) then I.piv i B - I.v i (I.a i)
    else I.piv i B - I.v i (I.a i) + 1
  else I.piv i B

open Classical in
/-- the values of the raw scale at the admissible bases -/
noncomputable def levels (i : A) : Finset ℤ := ((I.R i).powerset.filter fun B => I.Adm i B).image (I.phi0 i)

open Classical in
/-- the number of levels below 0 for a mild agent -/
noncomputable def low0 (i : A) : ℤ := if I.Mild i then ((I.levels i).filter (· < 0)).card else 0

/-- the scale `φ_i`: the admissible bases numbered by consecutive integers in the order of `phi0`, from 0 on; for a mild agent shifted so
that `φ({b}) = φ({c,d}) = 0`. It has at most 16 values (`phi_range`). -/
noncomputable def phi (i : A) (B : Finset G) : ℤ :=
  ((I.levels i).filter (· < I.phi0 i B)).card - I.low0 i

/-- `T` is the K edge of `i` at `B` -/
def KEdge (i : A) (B T : Finset G) : Prop := I.Mild i ∧ B = {I.b i} ∧ T = I.K i

/-! ### States -/

open Classical in
/-- the goods in no base -/
noncomputable def J (P : State A G) : Finset G := univ.filter fun g => ∀ i, g ∉ P i

def Needed (P : State A G) (g : G) : Prop := ∃ i, I.IsEdge i (P i) {g}

/-- the bases are disjoint sets of valued goods -/
structure IsState (P : State A G) : Prop where
  sub : ∀ i, P i ⊆ I.R i
  disj : ∀ i j, i ≠ j → Disjoint (P i) (P j)

structure Valid (P : State A G) : Prop extends I.IsState P where
  v1 : ∀ g ∈ J P, ¬ I.Needed P g
  v2 : ∀ i, 2 ≤ (P i).card → ∀ g ∈ P i, ¬ I.Needed P g
  v3 : ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P i

def Frozen (P : State A G) (i : A) : Prop := ∃ g, P i = {g} ∧ I.Needed P g
def Free (P : State A G) (i : A) : Prop := ¬ I.Frozen P i
def Live (P : State A G) (i : A) : Prop := ¬ I.AbsSafe i (P i)

/-- `X` is a valid split of `P`: the owner map `X` extends the bases, gives the goods of `J` to free agents, and no bundle strictly
contains an edge of another agent -/
def IsSplit (P : State A G) (X : G → A) : Prop :=
  (∀ i, ∀ g ∈ P i, X g = i) ∧ (∀ g ∈ J P, I.Free P (X g)) ∧
    ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ univ.filter fun g => X g = i

/-- `P` has a valid split -/
def HasSplit (P : State A G) : Prop := ∃ X : G → A, I.IsSplit P X

end Core

/-- strong EFX₀ for an owner map, values given by agent -/
def EFX0G (v : A → G → ℕ) (X : G → A) : Prop :=
  ∀ i j, i ≠ j → ∀ h, X h = j → ∑ g ∈ (univ.filter fun g => X g = j).erase h, v i g ≤ ∑ g ∈ univ.filter (fun g => X g = i), v i g

end EFX.K4
