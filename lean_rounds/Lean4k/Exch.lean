import Lean4k.Defs
/-!
# Exchanges (FULL 5.6)

An exchange is described by the new state `P'`: `Exch P P'` says that every agent keeps its base or has a new base of one of the kinds
(i)-(vi) of Lemma 5.6, with the side conditions F1 and F2. `Deliver` is the part of an exchange that happens inside one zone (5.2).
-/
set_option autoImplicit false
open Finset

namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the kinds of new bases in Lemma 5.6 -/
inductive Kind (P P' : State A G) (y : A) : Prop
  | same : P' y = P y → Kind P P' y
  | edge : I.Hard P y (P' y) → Kind P P' y                                                        -- (i)
  | path (k : G) : I.InQ0 P y → k ∈ P y → P' y = {I.tq P y, k} → Kind P P' y                       -- (ii)
  | top : I.InH P y → ¬ I.Locked y → P' y = {I.a y} → Kind P P' y                                  -- (iii)
  | soft : I.Soft P y → P' y = I.K y → Kind P P' y                                                -- (iv)
  | fall (m : A) : I.Zt P y → P' y = {I.b y} → I.Low P m → I.a m = I.a y → P' m = {I.a y} → Kind P P' y    -- (v)
  | fallK (m : A) : I.Zt P y → P' y = I.K y → I.Low P m → I.a m = I.a y → P' m = {I.a y} → Kind P P' y     -- (vi)
  | pathH (k : G) : I.InH P y → k ∈ P y → P' y = {I.tq P y, k} → Kind P P' y                       -- (ii) for a member of H

/-- `y = z_t` falls in the exchange: it had `{a_y}` and is low afterwards -/
def Falls (P P' : State A G) (y : A) : Prop := I.Zt P y ∧ (P' y = {I.b y} ∨ P' y = I.K y)

/-- goods that are in `J` or in the base of a free agent (condition F1) -/
def Loose (P : State A G) (g : G) : Prop := g ∈ J P ∨ ∃ j, I.Free P j ∧ g ∈ P j

/-- the hypotheses of Lemma 5.6, apart from the exception, and Rule s -/
structure Exch (P P' : State A G) : Prop where
  st : I.IsState P'
  kind : ∀ y, I.Kind P P' y
  srcJ : ∀ g ∈ J P', I.Loose P g
  src2 : ∀ y, P' y ≠ P y → 2 ≤ (P' y).card → ∀ g ∈ P' y, I.Loose P g
  clm : ∀ x, P' x ≠ P x → 3 ≤ (P' x).card → ∃ o, (I.InS P o ∨ ∃ u, I.InU P u ∧ o = I.cend P u) ∧ I.Claim P o x (P' x) ∧
    P' o ≠ P o ∧ (I.InQ0 P o → P' o = I.E P o)
  /-- Rule s: if `z_t` moves and `low_t ≠ ∅`, then `{t}` goes to a member of `low_t` -/
  rs : ∀ z, I.Zt P z → I.LowT P (I.a z) → P' z ≠ P z → ∃ m, I.Low P m ∧ I.a m = I.a z ∧ P' m = {I.a z}
  kv : ∀ y, I.Zt P y → P' y = {I.b y} → ∃ g ∈ I.K y, g ∈ J P ∨ ∃ i, g ∈ P i ∧ (P i).card ≤ 2

/-- inside the zone of `y`, the agents `m` with `f m = some B` get new bases of the kinds (i), (ii), `y` gives its whole base away, and the goods
`W` become available, at the cost `D ⊆ J` -/
structure Deliver (P : State A G) (y : A) (f : A → Option (Finset G)) (W D : Finset G) : Prop where
  dJ : D ⊆ J P
  dom : ∀ m B, f m = some B → I.Desc P y m ∧ m ≠ y ∧ (B = I.E P m ∨ ∃ k ∈ P m, B = {I.tq P m, k})
  sub : ∀ m B, f m = some B → B ⊆ I.zone P y ∪ D
  wsub : W ⊆ I.zone P y ∪ D
  fresh : ∀ x g, g ∈ P x → x ≠ y → f x = none → g ∉ W ∧ ∀ m B, f m = some B → g ∉ B
  disj : ∀ m m' B B', m ≠ m' → f m = some B → f m' = some B' → Disjoint B B'
  wdisj : ∀ m B, f m = some B → Disjoint B W

/-! ### 7.1: the types of an option `α` of `v ∈ U` -/
variable {I} {P : State A G} {C : A → Option A}

/-- there is an agent of `S` on the walk from `x` -/
def Frame.HasS (F : I.Frame P C) (x : A) : Prop := ∃ k r, F.Reach x k r ∧ I.InS P r

inductive Ty | F | M | R | S | S' | N | E | E'
  deriving DecidableEq

def Frame.IsTy (F : I.Frame P C) (α : Arc A G) : Ty → Prop
  | .F => α.D = ∅
  | .M => α.D ≠ ∅ ∧ I.InH P α.x ∧ ¬ F.HasS α.x
  | .R => α.D ≠ ∅ ∧ α.T.card = 2 ∧ F.HasS α.x ∧ (I.InH P α.x ∨ (I.Frozen P α.x ∧ ¬ I.ZU P α.x))
  | .S => α.D ≠ ∅ ∧ I.ZU P α.x ∧ I.b α.x ∉ J P
  | .S' => α.D ≠ ∅ ∧ I.ZU P α.x ∧ I.b α.x ∈ α.D
  | .N => α.D ≠ ∅ ∧ I.TypeN P α.x ∧ α.T = I.T3 α.x
  | .E => α.D ≠ ∅ ∧ α.T = I.T3 α.x ∧ I.Light α.x ∧ I.Zt P α.x ∧ I.LowT P (I.a α.x) ∧ ¬ I.UT P (I.a α.x) ∧ I.b α.x ∉ J P
  | .E' => α.D ≠ ∅ ∧ α.T = I.T3 α.x ∧ I.Light α.x ∧ I.Zt P α.x ∧ I.LowT P (I.a α.x) ∧ ¬ I.UT P (I.a α.x) ∧ I.b α.x ∈ α.D

end Core
end EFX.K4
