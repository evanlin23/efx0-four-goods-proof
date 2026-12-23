import Lean4k.Core
/-!
# Definitions of §§3-5: low, high, U, the class TT*, Q, S, H, Q⁰, children, chains, zones, claims, commits, the order
-/
set_option autoImplicit false
open Finset

namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]

namespace Core
variable (I : Core A G)

/-! ### §3 names -/

def Low (P : State A G) (i : A) : Prop := I.Mild i ∧ I.val i (P i) < I.v i (I.a i)
def High (P : State A G) (i : A) : Prop := I.Mild i ∧ I.v i (I.a i) ≤ I.val i (P i)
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
/-- an edge that is not a soft edge -/
def Hard (P : State A G) (i : A) (T : Finset G) : Prop := I.IsEdge i (P i) T ∧ ¬ (I.Soft P i ∧ T = I.K i)

/-- the class TT* -/
structure TT (P : State A G) : Prop where
  valid : I.Valid P
  adm : ∀ i, I.Adm i (P i)
  top : ∀ i, I.Low P i → ∃ z, I.Zt P z ∧ I.a z = I.a i

open Classical in
/-- `Φ`: the number of high agents -/
noncomputable def Phi (P : State A G) : ℕ := (univ.filter fun i => I.High P i).card
/-- `Σ`: the sum of the `φ_i` -/
noncomputable def Sig (P : State A G) : ℤ := ∑ i, I.phi i (P i)
open Classical in
/-- `Λ`: the number of lazy agents -/
noncomputable def Lam (P : State A G) : ℕ := (univ.filter fun i => I.Lazy P i).card

/-- `P'` is better than `P` in `(Φ, Σ)`: Σ rises and Φ does not fall. (In the release: `(Φ, Σ)` rises lexicographically, so that Σ may fall.) -/
def Better2 (P P' : State A G) : Prop := I.Phi P ≤ I.Phi P' ∧ I.Sig P < I.Sig P'

/-- a state of TT* that is maximal for `(Φ, Σ)`. This is all that §4 uses, and it holds for the state P^ of 9.1 as well. -/
structure Max2 (P : State A G) : Prop extends I.TT P where
  max : ∀ P', I.TT P' → ¬ I.Better2 P P'

/-! ### §4 names -/

/-- `Q`: the live agents whose base is in the table of 2.2 -/
def InQ (P : State A G) (q : A) : Prop := I.Tab q (P q)
/-- the edge `E_q` of a member of `Q` -/
def E (P : State A G) (q : A) : Finset G := I.R q \ P q
/-- the top `t_q` of `E_q` -/
noncomputable def tq (P : State A G) (q : A) : G := I.topE q (P q)
/-- `S`: the live free agents with one good that are not soft -/
def InS (P : State A G) (o : A) : Prop := I.Free P o ∧ I.Live P o ∧ (P o).card = 1 ∧ ¬ I.Soft P o

/-- `H`: the members of `Q` whose base is a hard edge of an agent outside `Q`, or is `E_{q'}` for some `q' ∈ H` -/
inductive InH (P : State A G) : A → Prop
  | base (q x : A) : I.InQ P q → ¬ I.InQ P x → I.Hard P x (P q) → InH P q
  | step (q q' : A) : I.InQ P q → InH P q' → P q = I.E P q' → InH P q

def InQ0 (P : State A G) (q : A) : Prop := I.InQ P q ∧ ¬ I.InH P q

/-- `q` is a child of `o` -/
def Child (P : State A G) (o q : A) : Prop :=
  (I.InS P o ∨ I.InQ P o ∨ I.InU P o) ∧ I.InQ0 P q ∧ q ≠ o ∧
    ((¬ I.Locked q ∧ I.tq P q ∈ P o) ∨ (I.Locked q ∧ I.E P q = P o))

/-- `x` is `o` or a descendant of `o` -/
def Desc (P : State A G) : A → A → Prop := Relation.ReflTransGen (I.Child P)

open Classical in
/-- the zone of `o` -/
noncomputable def zone (P : State A G) (o : A) : Finset G := univ.filter fun g => ∃ x, I.Desc P o x ∧ g ∈ P x

open Classical in
/-- the next agent on a chain: a child `c` of `z` with `E_c = B_z`, chosen as a function of the set of such children -/
noncomputable def nextC (P : State A G) (z : A) : Option A :=
  if h : ∃ c, I.Child P z c ∧ I.E P c = P z then some h.choose else none

/-- `z` is the end of the chain of `u` -/
def ChainEnd (P : State A G) (u z : A) : Prop :=
  Relation.ReflTransGen (fun x y => I.nextC P x = some y) u z ∧ I.nextC P z = none

open Classical in
/-- `e(u)`: the end of the chain of `u`; equal to `u` for an agent without a chain, so also for `u ∈ S` -/
noncomputable def cend (P : State A G) (u : A) : A := if h : ∃ z, I.ChainEnd P u z then h.choose else u

/-! ### §5.1 claims, §3 commits -/

/-- `T` is a claim of `x` on `o` -/
def Claim (P : State A G) (o x : A) (T : Finset G) : Prop :=
  x ≠ o ∧ I.Hard P x T ∧ T ⊆ P o ∪ J P ∧ ∀ y T', y ≠ o → I.IsEdge y (P y) T' → ¬ T' ⊂ T

/-- `T_x = {b,c,d}_x` is an edge of type N -/
def TypeN (P : State A G) (x : A) : Prop :=
  I.Light x ∧ P x = {I.a x} ∧ (I.ClassH x ∨ (I.Mild x ∧ ¬ I.LowT P (I.a x)))

/-- `T_x = {b,c,d}_x` is a commit of the lazy agent `u`. The exit `x` can be of any type (more general than in FULL_TARGET4, where it has type N). -/
def IsCommit (P : State A G) (u x : A) : Prop :=
  I.Lazy P u ∧ I.Claim P (I.cend P u) x (I.T3 x) ∧ P (I.cend P u) ⊂ I.T3 x

/-- the cost of a commit: `D_u = T_u ∖ B_z` -/
noncomputable def cst (P : State A G) (u x : A) : Finset G := I.T3 x \ P (I.cend P u)

/-- a commit system: `C u = some x` means that `u` is committed with the edge `T_x` -/
structure CSys (P : State A G) (C : A → Option A) : Prop where
  com : ∀ u x, C u = some x → I.IsCommit P u x
  disj : ∀ u u' x x', u ≠ u' → C u = some x → C u' = some x' → Disjoint (I.cst P u x) (I.cst P u' x')

/-- `|C|` -/
def nC (C : A → Option A) : ℕ := (univ.filter fun u => (C u).isSome).card

/-- `(P', C')` is better than `(P, C)`: Σ rises and Φ does not fall, or both stay and `(|C|, −Λ)` rises lexicographically -/
def Better (P : State A G) (C : A → Option A) (P' : State A G) (C' : A → Option A) : Prop :=
  I.Better2 P P' ∨ (I.Phi P = I.Phi P' ∧ I.Sig P = I.Sig P' ∧
    (nC C < nC C' ∨ (nC C = nC C' ∧ I.Lam P' < I.Lam P)))

structure Optimal (P : State A G) (C : A → Option A) : Prop where
  tt : I.TT P
  csys : I.CSys P C
  max : ∀ P' C', I.TT P' → I.CSys P' C' → ¬ I.Better P C P' C'

open Classical in
/-- `⋃ D_u` over the committed agents -/
noncomputable def comGoods (P : State A G) (C : A → Option A) : Finset G :=
  univ.filter fun g => ∃ u x, C u = some x ∧ g ∈ I.cst P u x

/-- `G = J ∖ ⋃ D_u` (called `GJ` here) -/
noncomputable def GJ (P : State A G) (C : A → Option A) : Finset G := J P \ I.comGoods P C

/-! ### §5.2 options and landings -/

end Core

/-- the data of an option or landing: the exit or the soft agent landed on, the edge handed over, the path `q_1, …, q_k`, the cost -/
@[ext] structure Arc (A G : Type) where
  x : A
  T : Finset G
  path : List A
  D : Finset G

namespace Core
variable (I : Core A G)

/-- `α` is an option of `y`, form (R1) if the path is empty, form (R2) otherwise -/
def IsOption (P : State A G) (y : A) (α : Arc A G) : Prop :=
  ¬ I.InQ0 P α.x ∧ α.D = α.T ∩ J P ∧
  ((α.path = [] ∧ I.Claim P (I.cend P y) α.x α.T) ∨
   (∃ q ∈ α.path.getLast?, List.IsChain (I.Child P) (I.cend P y :: α.path) ∧ α.x ≠ q ∧ I.Hard P α.x α.T ∧
      ∃ h ∈ P q, ∃ g ∈ J P, α.T = {h, g}))

/-- `α` is a landing of `y` on the soft agent `α.x` -/
def IsLanding (P : State A G) (y : A) (α : Arc A G) : Prop :=
  I.Soft P α.x ∧ α.x ≠ y ∧ α.T = I.K α.x ∧
  ((α.path = [] ∧ (I.K α.x ∩ P (I.cend P y)).Nonempty ∧ I.K α.x \ P (I.cend P y) ⊆ J P ∧ α.D = I.K α.x \ P (I.cend P y)) ∨
   (∃ q ∈ α.path.getLast?, List.IsChain (I.Child P) (I.cend P y :: α.path) ∧
      ((∃ h ∈ P q, ∃ g ∈ J P, I.K α.x = {h, g} ∧ α.D = {g}) ∨
       (I.K α.x = P q ∧ ∃ g ∈ J P, α.D = {g} ∧
          List.IsChain (fun p q => I.E P q ⊆ P p ∪ {g}) (I.cend P y :: α.path)))))

/-- a landing of type III: `K_j` is the whole base of `e(y)` -/
def IsIII (P : State A G) (y : A) (α : Arc A G) : Prop := α.path = [] ∧ I.K α.x = P (I.cend P y)

/-- what an agent of `S` may use: an option, or a landing on a committed soft agent, with cost outside the commits -/
def SArc (P : State A G) (C : A → Option A) (o : A) (α : Arc A G) : Prop :=
  (I.IsOption P o α ∨ (I.IsLanding P o α ∧ (C α.x).isSome)) ∧ α.D ⊆ I.GJ P C

/-- a choice of options for a subset `S'` of `S` with disjoint costs -/
structure PCover (P : State A G) (C : A → Option A) (σ : A → Option (Arc A G)) : Prop where
  ok : ∀ o α, σ o = some α → I.InS P o ∧ I.SArc P C o α
  disj : ∀ o o' α α', o ≠ o' → σ o = some α → σ o' = some α' → Disjoint α.D α'.D

open Classical in
/-- `G₀`: the goods of `G` that no option of `S'` uses -/
noncomputable def G0 (P : State A G) (C : A → Option A) (σ : A → Option (Arc A G)) : Finset G :=
  (I.GJ P C).filter fun g => ∀ o α, σ o = some α → g ∉ α.D

/-- §5.5: options for all of `S`, and the successor `nx` of the frozen agents (Rule s) and of the members of `H` -/
structure Frame (P : State A G) (C : A → Option A) where
  σ : A → Option (Arc A G)
  nx : A → A
  rk : A → ℕ
  cov : I.PCover P C σ
  all : ∀ o, I.InS P o → (σ o).isSome
  frz : ∀ y g, P y = {g} → I.Needed P g → I.IsEdge (nx y) (P (nx y)) {g} ∧
    (I.LowT P g → I.Low P (nx y) ∧ I.a (nx y) = g) ∧ (I.UT P g → I.InU P (nx y) ∧ I.a (nx y) = g)
  hh : ∀ q, I.InH P q → (¬ I.InQ P (nx q) ∧ I.Hard P (nx q) (P q)) ∨ (I.InH P (nx q) ∧ P q = I.E P (nx q) ∧ rk (nx q) < rk q)

namespace Frame
variable {I} {P : State A G} {C : A → Option A} (F : I.Frame P C)

/-- the exit that an agent of `S` leads to: the exit of its option, or `x_j` if it lands on the committed `j` -/
def exitS (o : A) : A := match F.σ o with
  | some α => (C α.x).getD α.x
  | none => o

open Classical in
/-- the map `s` of §5.5 on agents outside `Q⁰`; the agents on the path of an option are passed over -/
noncomputable def hop (y : A) : A := if I.InS P y then F.exitS y else F.nx y

/-- the walk from `x` reaches `y` after `k` steps without passing an agent `z_t` with `U_t ≠ ∅` before -/
def Reach (x : A) (k : ℕ) (y : A) : Prop := F.hop^[k] x = y ∧ ∀ l, l < k → ¬ I.ZU P (F.hop^[l] x)

/-- the walk from `x` ends at `z = z_t` and enters the node `n = n_t` -/
def Ends (x n : A) : Prop := ∃ k z, F.Reach x k z ∧ I.ZU P z ∧ n = F.nx z

/-- the walk from `x` has the last releaser `r`, whose option has the exit `w` -/
def LastRel (x r w : A) : Prop := I.InS P r ∧ w = F.exitS r ∧ (∃ k, F.Reach x k r) ∧
  ∃ k z, F.Reach w k z ∧ I.ZU P z ∧ ∀ l, l < k → I.InH P (F.hop^[l] w)

/-- the cost `D_r` of the option of `r ∈ S` -/
def DS (r : A) : Finset G := match F.σ r with
  | some α => α.D
  | none => ∅

/-- the edge that the option of `r ∈ S` hands out -/
def TS (r : A) : Finset G := match F.σ r with
  | some α => α.T
  | none => ∅

end Frame

/-- the situation from Section 6 on, as a proof by contradiction: a pair without an improvement whose state has no valid split -/
structure Ctx (P : State A G) (C : A → Option A) : Prop extends I.Optimal P C where
  ns : ¬ I.HasSplit P

end Core
end EFX.K4
