import Lean4k.Reduction.Core
/-!
# States: the definitions

Edges, admissible bases, the scale φ, states, the kinds of agents, children, chains, zones, claims, commits and the key.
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
/-- `{b, c, d}`: the edge `T_x` of a light agent at `{a_x}` -/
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

/-- the live admissible bases with two goods that are not lazy. The edge is always `R_i ∖ B`. -/
def Tab (i : A) (B : Finset G) : Prop :=
  ¬ I.Rank3 i ∧ ¬ I.Safe i B ∧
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
def Live (P : State A G) (i : A) : Prop := ¬ I.Safe i (P i)

/-- `X` is a valid split of `P`: the owner map `X` extends the bases, and no bundle strictly contains an edge of another agent -/
def IsSplit (P : State A G) (X : G → A) : Prop :=
  (∀ i, ∀ g ∈ P i, X g = i) ∧ ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ univ.filter fun g => X g = i

/-- `P` has a valid split -/
def HasSplit (P : State A G) : Prop := ∃ X : G → A, I.IsSplit P X


/-- a good of `J` or of the base of a free agent. In a valid state it is not needed. -/
def Loose (P : State A G) (g : G) : Prop := g ∈ J P ∨ ∃ i, I.Free P i ∧ g ∈ P i

/-! ### Kinds of agents in a state -/

def Low (P : State A G) (i : A) : Prop := I.Mild i ∧ I.val i (P i) < I.v i (I.a i)
def Soft (P : State A G) (i : A) : Prop := I.Mild i ∧ I.Free P i ∧ P i = {I.b i}
def Lazy (P : State A G) (i : A) : Prop := I.Mild i ∧ P i = I.K i
/-- the set `U` -/
def InU (P : State A G) (i : A) : Prop := I.Soft P i ∨ I.Lazy P i
/-- `low_t ≠ ∅` -/
def LowT (P : State A G) (t : G) : Prop := ∃ i, I.Low P i ∧ I.a i = t
/-- `U_t ≠ ∅` -/
def UT (P : State A G) (t : G) : Prop := ∃ i, I.InU P i ∧ I.a i = t
/-- a mild agent whose base is its top. If `LowT P t`, the one with top `t` is `z_t`. -/
def Zt (P : State A G) (z : A) : Prop := I.Mild z ∧ P z = {I.a z}
/-- an agent `z_t` with `U_t ≠ ∅` -/
def ZU (P : State A G) (z : A) : Prop := I.Zt P z ∧ I.UT P (I.a z)
/-- `S`: the live free agents with at most one good that are not soft -/
def InS (P : State A G) (o : A) : Prop := I.Free P o ∧ I.Live P o ∧ (P o).card ≤ 1 ∧ ¬ I.Soft P o
/-- `Q`: the live agents whose base is in the table -/
def InQ (P : State A G) (q : A) : Prop := I.Tab q (P q)
/-- the edge `E_q` of a member of `Q` -/
def E (P : State A G) (q : A) : Finset G := I.R q \ P q
/-- the good `t_q` of `E_q` -/
noncomputable def tq (P : State A G) (q : A) : G := I.topE q (P q)
/-- an edge that is not the soft edge `K_j` of a soft agent `j` -/
def Hard (P : State A G) (i : A) (T : Finset G) : Prop := I.IsEdge i (P i) T ∧ ¬ (I.Soft P i ∧ T = I.K i)

/-- a regular state -/
structure Regular (P : State A G) : Prop where
  valid : I.Valid P
  adm : ∀ i, I.Adm i (P i)
  top : ∀ i, I.Low P i → ∃ z, I.Zt P z ∧ I.a z = I.a i

/-! ### Children, chains, zones -/

/-- `q` is a child of `y` -/
def Child (P : State A G) (y q : A) : Prop := I.InQ P q ∧ I.E P q ⊆ P y ∪ J P
/-- `x` is `y` or a descendant of `y` -/
def Desc (P : State A G) : A → A → Prop := Relation.ReflTransGen (I.Child P)
open Classical in
/-- the zone of `y` -/
noncomputable def zone (P : State A G) (y : A) : Finset G := univ.filter fun g => ∃ x, I.Desc P y x ∧ g ∈ P x
open Classical in
/-- the next agent on a chain: some `q ∈ Q` with `E_q = B_y`, chosen as a function of the set of such agents -/
noncomputable def nextC (P : State A G) (y : A) : Option A :=
  if h : ∃ q, I.InQ P q ∧ I.E P q = P y then some h.choose else none
/-- `z` is the end of the chain of `u` -/
def ChainEnd (P : State A G) (u z : A) : Prop := Relation.ReflTransGen (fun x y => I.nextC P x = some y) u z ∧ I.nextC P z = none
open Classical in
/-- `e(u)`: the end of the chain of `u` -/
noncomputable def cend (P : State A G) (u : A) : A := if h : ∃ z, I.ChainEnd P u z then h.choose else u

/-! ### Claims, commits, the key -/

/-- `T` is a claim of `x` on `o` -/
def Claim (P : State A G) (o x : A) (T : Finset G) : Prop :=
  x ≠ o ∧ I.IsEdge x (P x) T ∧ T ⊆ P o ∪ J P ∧ ∀ y T', y ≠ o → I.IsEdge y (P y) T' → ¬ T' ⊂ T
/-- the edge `T_x = {b,c,d}_x` is a commit of the lazy agent `u` -/
def IsCommit (P : State A G) (u x : A) : Prop :=
  I.Lazy P u ∧ I.Claim P (I.cend P u) x (I.T3 x) ∧ P (I.cend P u) ⊂ I.T3 x
/-- the cost of a commit -/
noncomputable def cst (P : State A G) (u x : A) : Finset G := I.T3 x \ P (I.cend P u)
/-- a commit system: `C u = some x` means that `u` is committed with the edge `T_x` -/
structure CSys (P : State A G) (C : A → Option A) : Prop where
  com : ∀ u x, C u = some x → I.IsCommit P u x
  disj : ∀ u u' x x', u ≠ u' → C u = some x → C u' = some x' → Disjoint (I.cst P u x) (I.cst P u' x')

/-- `Σ`: the sum of the `φ_i` -/
noncomputable def Sig (P : State A G) : ℤ := ∑ i, I.phi i (P i)
/-- `|C|` -/
def nC (C : A → Option A) : ℕ := (univ.filter fun u => (C u).isSome).card
open Classical in
/-- `Λ`: the number of lazy agents -/
noncomputable def Lam (P : State A G) : ℕ := (univ.filter fun i => I.Lazy P i).card

/-- the key `(Σ, |C|, −Λ)` of `(P', C')` is larger than the key of `(P, C)` -/
def KeyLt (P : State A G) (C : A → Option A) (P' : State A G) (C' : A → Option A) : Prop :=
  I.Sig P < I.Sig P' ∨ (I.Sig P = I.Sig P' ∧ (nC C < nC C' ∨ (nC C = nC C' ∧ I.Lam P' < I.Lam P)))

/-- `(P, C)` is a regular pair -/
def Reg (s : State A G × (A → Option A)) : Prop := I.Regular s.1 ∧ I.CSys s.1 s.2

/-- `s'` is an **improvement** of `s`: a regular pair with a larger key -/
def Improves (s s' : State A G × (A → Option A)) : Prop := I.Reg s' ∧ I.KeyLt s.1 s.2 s'.1 s'.2

/-- `s 0, …, s k` is a run of `k` improvements from a regular pair -/
def IsRun (k : ℕ) (s : ℕ → State A G × (A → Option A)) : Prop := I.Reg (s 0) ∧ ∀ i, i < k → I.Improves (s i) (s (i + 1))

/-- a regular state for which no regular state has a larger `Σ` -/
structure Maximal (P : State A G) : Prop extends I.Regular P where
  max : ∀ P', I.Regular P' → I.Sig P' ≤ I.Sig P

/-- a regular pair without an improvement -/
structure Optimal (P : State A G) (C : A → Option A) : Prop where
  reg : I.Regular P
  csys : I.CSys P C
  max : ∀ P' C', I.Regular P' → I.CSys P' C' → ¬ I.KeyLt P C P' C'

end Core

end EFX.K4
