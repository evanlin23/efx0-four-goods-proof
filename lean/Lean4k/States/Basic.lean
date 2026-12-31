import Lean4k.Reduction.Core
/-!
# Holdings, scores, claims and states: the definitions of Section 2.3 (frozen)
-/
set_option autoImplicit false
open Finset

namespace EFX.K4

variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]

/-- a state gives every agent a set of goods, its holding -/
abbrev State (A G : Type) := A → Finset G

namespace Core
variable (I : Core A G)

/-! ### One agent -/

/-- `R_i`: the relevant goods -/
def R (i : A) : Finset G := {I.a i, I.b i, I.c i, I.d i}
/-- the value of a set of goods -/
def val (i : A) (S : Finset G) : ℕ := ∑ g ∈ S, I.v i g
/-- `K_i = {c_i, d_i}` -/
def K (i : A) : Finset G := {I.c i, I.d i}

/-- a set of relevant goods is **safe** if it is worth at least all other relevant goods together -/
def Safe (i : A) (B : Finset G) : Prop := I.val i (I.R i \ B) ≤ I.val i B
/-- **mild** agents: `b < c + d < a` -/
def Mild (i : A) : Prop := I.v i (I.b i) < I.v i (I.c i) + I.v i (I.d i) ∧ I.v i (I.c i) + I.v i (I.d i) < I.v i (I.a i)

/-- **middle pairs** (Definition 2.1): pairs that are worth more than `a` and are not safe; `{a, d}` only if also `b + d > a` -/
def MidPair (i : A) (B : Finset G) : Prop :=
  B ⊆ I.R i ∧ B.card = 2 ∧ I.v i (I.a i) < I.val i B ∧ ¬ I.Safe i B ∧
  (B = {I.a i, I.d i} → I.v i (I.a i) < I.v i (I.b i) + I.v i (I.d i))

/-- the **holdings** of `i` (Definition 2.1): the first column of the table -/
def Hold (i : A) (B : Finset G) : Prop :=
  B = ∅ ∨ (∃ g ∈ I.R i, B = {g}) ∨ (I.Mild i ∧ B = I.K i) ∨ I.MidPair i B ∨ (B ⊆ I.R i ∧ I.Safe i B)

open Classical in
/-- the **score** of a holding (Definition 2.1): the second column of the table -/
noncomputable def score (i : A) (B : Finset G) : ℕ :=
  if B ⊆ I.R i ∧ I.Safe i B then 6
  else if I.MidPair i B then 5
  else if B = {I.a i} then 4
  else if B = {I.b i} ∨ (I.Mild i ∧ B = I.K i) then 3
  else if B = {I.c i} then 2
  else if B = {I.d i} then 1
  else 0

/-- `T` is a **claim** of `i` at the holding `B` (Definition 2.1): inclusion-minimal among the sets of relevant goods outside `B` that are worth
more than `B` -/
def Claim (i : A) (B T : Finset G) : Prop :=
  T ⊆ I.R i \ B ∧ I.val i B < I.val i T ∧ ∀ T', T' ⊂ T → I.val i T' ≤ I.val i B

/-! ### States -/

open Classical in
/-- the leftover goods: the goods in no holding -/
noncomputable def J (P : State A G) : Finset G := univ.filter fun g => ∀ i, g ∉ P i

/-- a **state**: pairwise disjoint holdings -/
structure IsState (P : State A G) : Prop where
  hold : ∀ i, I.Hold i (P i)
  disj : ∀ i j, i ≠ j → Disjoint (P i) (P j)

/-- some agent **wants** the good `g` -/
def Wanted (P : State A G) (g : G) : Prop := ∃ i, I.Claim i (P i) {g}
/-- a **frozen** agent holds a single wanted good -/
def Frozen (P : State A G) (i : A) : Prop := ∃ g, P i = {g} ∧ I.Wanted P g
/-- a mild agent is **low** if its score is less than 4 -/
def Low (P : State A G) (i : A) : Prop := I.Mild i ∧ I.score i (P i) < 4
/-- `S` is **clean** for `i`: it strictly contains no claim of an agent other than `i` -/
def Clean (P : State A G) (i : A) (S : Finset G) : Prop := ∀ j T, j ≠ i → I.Claim j (P j) T → ¬ T ⊂ S

/-- **valid states** (Definition 2.2) -/
structure Valid (P : State A G) : Prop extends I.IsState P where
  /-- (V1) every wanted good is the whole holding of some agent -/
  v1 : ∀ g, I.Wanted P g → ∃ i, P i = {g}
  /-- (V2) every holding is clean for its owner -/
  v2 : ∀ i, I.Clean P i (P i)
  /-- (V3) the top of a low agent is the holding of a mild agent with the same top -/
  v3 : ∀ i, I.Low P i → ∃ z, I.Mild z ∧ I.a z = I.a i ∧ P z = {I.a i}

/-- the owner map `X` **finishes** `P`: it extends the holdings, and every bundle is clean for its owner -/
def IsFinish (P : State A G) (X : G → A) : Prop :=
  (∀ i, ∀ g ∈ P i, X g = i) ∧ ∀ i, I.Clean P i (univ.filter fun g => X g = i)
/-- `P` can **finish** -/
def CanFinish (P : State A G) : Prop := ∃ X : G → A, I.IsFinish P X

/-- the total score -/
noncomputable def tot (P : State A G) : ℕ := ∑ i, I.score i (P i)

/-! ### Kinds of agents in a state -/

/-- a **small** agent is not frozen, has a claim and has at most one good -/
def Small (P : State A G) (i : A) : Prop := ¬ I.Frozen P i ∧ (∃ T, I.Claim i (P i) T) ∧ (P i).card ≤ 1
/-- a **soft** agent is a small mild agent that holds `{b}` -/
def Soft (P : State A G) (i : A) : Prop := I.Small P i ∧ I.Mild i ∧ P i = {I.b i}
/-- a **lazy** agent is a mild agent that holds `K` -/
def Lazy (P : State A G) (i : A) : Prop := I.Mild i ∧ P i = I.K i
/-- a **middle** agent holds a middle pair -/
def Middle (P : State A G) (q : A) : Prop := I.MidPair q (P q)
/-- `E_q`: the only claim of a middle agent -/
def E (P : State A G) (q : A) : Finset G := I.R q \ P q
/-- a **leader** is a mild agent that holds its top such that some low agent has the same top -/
def Leader (P : State A G) (z : A) : Prop := I.Mild z ∧ P z = {I.a z} ∧ ∃ i, I.Low P i ∧ I.a i = I.a z

open Classical in
/-- the **key good** `t_w`: `b_w` for a leader, and the best good of `E_w` for a middle agent -/
noncomputable def key (P : State A G) (w : A) : G := if I.a w ∈ P w then I.b w else I.a w

end Core
end EFX.K4
