import Lean4k.Reduction.Core
/-!
# States: the definitions

Edges, admissible bases, the scale φ, states, regular states and the kinds of agents. The key is defined in `Key/Defs.lean`.
-/
set_option autoImplicit false
open Finset

namespace EFX.K4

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
/-- `{b, c, d}`: the only edge with three goods, at the base `{a}` -/
def T3 (i : A) : Finset G := {I.b i, I.c i, I.d i}

def Rank3 (i : A) : Prop := I.d i = I.c i
def Mild (i : A) : Prop := ¬ I.Rank3 i ∧ I.v i (I.b i) < I.v i (I.c i) + I.v i (I.d i) ∧ I.v i (I.c i) + I.v i (I.d i) < I.v i (I.a i)
def Light (i : A) : Prop := ¬ I.Rank3 i ∧ I.v i (I.b i) + I.v i (I.c i) < I.v i (I.a i)
def Locked (i : A) : Prop := ¬ I.Rank3 i ∧ I.v i (I.a i) < I.v i (I.b i) + I.v i (I.d i) ∧
  I.v i (I.a i) + I.v i (I.d i) < I.v i (I.b i) + I.v i (I.c i)

/-- `T` is an edge of `i` at the base `B`: inclusion-minimal in `R_i ∖ B` with value above that of `B` -/
def IsEdge (i : A) (B T : Finset G) : Prop :=
  T ⊆ I.R i \ B ∧ I.val i B < I.val i T ∧ ∀ T', T' ⊂ T → I.val i T' ≤ I.val i B

def Safe (i : A) (B : Finset G) : Prop := I.val i (I.R i \ B) ≤ I.val i B

/-- the admissible bases -/
def Adm (i : A) (B : Finset G) : Prop :=
  B = ∅ ∨ (∃ g ∈ I.R i, B = {g}) ∨ (B ⊆ I.R i ∧ I.Safe i B) ∨
  (B ⊆ I.T3 i ∧ B.card = 2 ∧ I.v i (I.a i) < I.val i B) ∨ (I.Mild i ∧ B = I.K i) ∨ (I.Locked i ∧ B = {I.a i, I.d i})

/-- the bases of Lemma 3.1(b): admissible, at least two goods, not safe, and not `K_i` for a mild agent. The edge is always `R_i ∖ B`. -/
def Tab (i : A) (B : Finset G) : Prop :=
  ¬ I.Rank3 i ∧ ¬ I.Safe i B ∧
  ((¬ I.Locked i ∧ B ⊆ I.T3 i ∧ B.card = 2 ∧ I.v i (I.a i) < I.val i B) ∨
   (I.Locked i ∧ B = {I.b i, I.d i}) ∨
   (I.Locked i ∧ B = {I.c i, I.d i} ∧ I.v i (I.a i) < I.v i (I.c i) + I.v i (I.d i)) ∨
   (I.Locked i ∧ B = {I.a i, I.d i}))

open Classical in
/-- the lead good `t` of a base as in Lemma 3.1(b): the best good of `R_i ∖ B` -/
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
/-- the loose goods: the goods in no base -/
noncomputable def J (P : State A G) : Finset G := univ.filter fun g => ∀ i, g ∉ P i

def Needed (P : State A G) (g : G) : Prop := ∃ i, I.IsEdge i (P i) {g}

/-- the bases are disjoint sets of relevant goods -/
structure IsState (P : State A G) : Prop where
  sub : ∀ i, P i ⊆ I.R i
  disj : ∀ i j, i ≠ j → Disjoint (P i) (P j)

/-- (V1) and (V2) -/
structure Valid (P : State A G) : Prop extends I.IsState P where
  v1 : ∀ g ∈ J P, ¬ I.Needed P g
  v2 : ∀ i, 2 ≤ (P i).card → ∀ g ∈ P i, ¬ I.Needed P g
  v3 : ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P i

def Frozen (P : State A G) (i : A) : Prop := ∃ g, P i = {g} ∧ I.Needed P g
def Free (P : State A G) (i : A) : Prop := ¬ I.Frozen P i
/-- the agent has an edge -/
def Live (P : State A G) (i : A) : Prop := ¬ I.Safe i (P i)
def Low (P : State A G) (i : A) : Prop := I.Mild i ∧ I.val i (P i) < I.v i (I.a i)
/-- `t` is the top of a low agent -/
def LowT (P : State A G) (t : G) : Prop := ∃ i, I.Low P i ∧ I.a i = t

/-- **regular states**: all bases are admissible, (V1), (V2), and (V3) in the field `top` -/
structure Regular (P : State A G) : Prop where
  valid : I.Valid P
  adm : ∀ i, I.Adm i (P i)
  top : ∀ i, I.Low P i → ∃ z, I.Mild z ∧ P z = {I.a z} ∧ I.a z = I.a i

/-- `X` is a split of `P`: the owner map `X` extends the bases, and no bundle strictly contains an edge of another agent -/
def IsSplit (P : State A G) (X : G → A) : Prop :=
  (∀ i, ∀ g ∈ P i, X g = i) ∧ ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ univ.filter fun g => X g = i

/-- `P` has a split -/
def HasSplit (P : State A G) : Prop := ∃ X : G → A, I.IsSplit P X

/-! ### Kinds of agents in a state -/

def Small (P : State A G) (i : A) : Prop := I.Free P i ∧ (P i).card ≤ 1
def Soft (P : State A G) (i : A) : Prop := I.Mild i ∧ I.Free P i ∧ P i = {I.b i}
def Lazy (P : State A G) (i : A) : Prop := I.Mild i ∧ P i = I.K i
/-- a pair agent has a base with at least two goods, has an edge, and is not lazy -/
def Pair (P : State A G) (q : A) : Prop := 2 ≤ (P q).card ∧ I.Live P q ∧ ¬ I.Lazy P q
/-- the only edge `E_q` of a pair agent -/
def E (P : State A G) (q : A) : Finset G := I.R q \ P q
/-- the lead good `t_q` of the base of a pair agent -/
noncomputable def tq (P : State A G) (q : A) : G := I.topE q (P q)
/-- a leader is a mild agent with its top as its base such that some low agent has the same top -/
def Leader (P : State A G) (z : A) : Prop := I.Mild z ∧ P z = {I.a z} ∧ I.LowT P (I.a z)

/-- `Σ`: the sum of the `φ_i` -/
noncomputable def Sig (P : State A G) : ℤ := ∑ i, I.phi i (P i)

/-- a regular state for which no regular state has a larger `Σ` -/
structure Maximal (P : State A G) : Prop extends I.Regular P where
  max : ∀ P', I.Regular P' → I.Sig P' ≤ I.Sig P

end Core

end EFX.K4
