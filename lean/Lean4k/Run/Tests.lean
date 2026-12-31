import Lean4k.Run.Timed
import Lean4k.Key.Defs
/-!
# Section 8: the program, tests of a state (frozen)

`D` has the values and the names of the goods of a reduced instance with the agents `Fin n` and the goods `Fin m`. A state is a table of holdings.
Every set below that is handled in one step has at most four goods. Larger sets are tables of truth values.
-/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
variable {n m : ℕ}

/-- a reduced instance as tables -/
structure Data (n m : ℕ) where
  v : Tab n (Tab m ℕ)
  a : Tab n (Fin m)
  b : Tab n (Fin m)
  c : Tab n (Fin m)
  d : Tab n (Fin m)

/-- all agents, or all goods -/
abbrev all (n : ℕ) : List (Fin n) := List.finRange n
/-- a state -/
abbrev St (n m : ℕ) := Tab n (Finset (Fin m))
/-- the full agents with their blockers and offers -/
abbrev Fu (n m : ℕ) := Tab n (Option (Fin n × Finset (Fin m)))

variable (D : Data n m)

/-! ### One agent -/

/-- the four relevant goods -/
def names (i : Fin n) : Timed (Fin m × Fin m × Fin m × Fin m) := do
  return (← D.a.get i, ← D.b.get i, ← D.c.get i, ← D.d.get i)
/-- `v_i(g)` if `g ∈ S`, and `0` otherwise -/
def term (i : Fin n) (S : Finset (Fin m)) (g : Fin m) : Timed ℕ := do
  let r ← D.v.get i
  let x ← r.get g
  op 1 (if g ∈ S then x else 0)
/-- the value of the relevant goods in `S` -/
def value (i : Fin n) (S : Finset (Fin m)) : Timed ℕ := do
  let (a, b, c, d) ← names D i
  let x ← term D i S a
  let y ← term D i S b
  let z ← term D i S c
  let w ← term D i S d
  op 3 (x + y + z + w)
/-- `R_i` -/
def rel (i : Fin n) : Timed (Finset (Fin m)) := do
  let (a, b, c, d) ← names D i
  op 4 {a, b, c, d}
/-- the sixteen subsets of `R_i` -/
def subs (i : Fin n) : Timed (List (Finset (Fin m))) := do
  let (a, b, c, d) ← names D i
  op 32 [∅, {a}, {b}, {c}, {d}, {a, b}, {a, c}, {a, d}, {b, c}, {b, d}, {c, d}, {a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}, {a, b, c, d}]
/-- `K_i` -/
def setK (i : Fin n) : Timed (Finset (Fin m)) := do op 2 {← D.c.get i, ← D.d.get i}
/-- is `T` a claim of `i` at the holding `B`? A set of which no good can be left out is minimal. -/
def isClaim (i : Fin n) (B T : Finset (Fin m)) : Timed Bool := do
  let R ← rel D i
  let (a, b, c, d) ← names D i
  let x ← value D i B
  let y ← value D i T
  let ya ← value D i (T.erase a)
  let yb ← value D i (T.erase b)
  let yc ← value D i (T.erase c)
  let yd ← value D i (T.erase d)
  op 24 (decide (T ⊆ R \ B ∧ x < y ∧ (a ∈ T → ya ≤ x) ∧ (b ∈ T → yb ≤ x) ∧ (c ∈ T → yc ≤ x) ∧ (d ∈ T → yd ≤ x)))
def isSafe (i : Fin n) (B : Finset (Fin m)) : Timed Bool := do
  let R ← rel D i
  let x ← value D i (R \ B)
  let y ← value D i B
  op 2 (decide (x ≤ y))
/-- `v_i({a}), v_i({b}), v_i({c}), v_i({d})` -/
def four (i : Fin n) : Timed (ℕ × ℕ × ℕ × ℕ) := do
  let (a, b, c, d) ← names D i
  op 4 (← term D i {a} a, ← term D i {b} b, ← term D i {c} c, ← term D i {d} d)
def isMild (i : Fin n) : Timed Bool := do
  let (x, y, z, w) ← four D i
  op 5 (decide (y < z + w ∧ z + w < x))
def isMid (i : Fin n) (B : Finset (Fin m)) : Timed Bool := do
  let R ← rel D i
  let (a, _, _, d) ← names D i
  let (x, y, _, w) ← four D i
  let e ← value D i B
  let s ← isSafe D i B
  op 15 (decide (B ⊆ R ∧ B.card = 2 ∧ x < e ∧ ¬ s = true ∧ (B = {a, d} → x < y + w)))
/-- the score, and `none` if `B` is not a holding -/
def rate (i : Fin n) (B : Finset (Fin m)) : Timed (Option ℕ) := do
  let R ← rel D i
  let (a, b, c, d) ← names D i
  let s ← isSafe D i B
  let q ← isMid D i B
  let mi ← isMild D i
  op 28 (if B ⊆ R ∧ s = true then some 6 else if q = true then some 5 else if B = {a} then some 4 else if B = {b} ∨ (mi = true ∧ B = {c, d}) then some 3
    else if B = {c} then some 2 else if B = {d} then some 1 else if B = ∅ then some 0 else none)

/-! ### States -/

variable (P : St n m)
/-- the claims at the holdings of `P` -/
def claims (j : Fin n) (T : Finset (Fin m)) : Timed Bool := do isClaim D j (← P.get j) T
/-- does an agent `j ≠ i` have a claim `T` with `q T`? -/
def anyClaim (i : Fin n) (q : Fin n → Finset (Fin m) → Timed Bool) : Timed Bool :=
  anyT (all n) fun j => do
    anyT (← subs D j) fun T => do
      let c ← claims D P j T
      let r ← q j T
      op 3 (decide (j ≠ i) && c && r)
/-- is `S` clean for `i`? -/
def isClean (i : Fin n) (S : Finset (Fin m)) : Timed Bool := do
  let b ← anyClaim D P i fun _ T => op 1 (decide (T ⊂ S))
  op 1 !b
def isWanted (g : Fin m) : Timed Bool := anyT (all n) fun i => do claims D P i (← op 1 {g})
def isFrozen (i : Fin n) : Timed Bool := do
  let (a, b, c, d) ← names D i
  let B ← P.get i
  anyT [a, b, c, d] fun g => do
    let w ← isWanted D P g
    op 3 (decide (B = {g}) && w)
def isLow (i : Fin n) : Timed Bool := do
  let mi ← isMild D i
  let r ← rate D i (← P.get i)
  op 3 (decide (mi = true ∧ r.getD 0 < 4))
def isLazy (i : Fin n) : Timed Bool := do
  let mi ← isMild D i
  op 2 (decide (mi = true ∧ (← P.get i) = (← setK D i)))
def isLeader (i : Fin n) : Timed Bool := do
  let mi ← isMild D i
  let a ← D.a.get i
  let e ← anyT (all n) fun j => do
    let lo ← isLow D P j
    op 2 (lo && decide ((← D.a.get j) = a))
  op 4 (decide (mi = true ∧ (← P.get i) = {a} ∧ e = true))
/-- is the good in no holding? -/
def isLeft (g : Fin m) : Timed Bool := allT (all n) fun i => do op 1 (decide (g ∉ (← P.get i)))
/-- (V1) to (V3) and the definition of a state -/
def isValid : Timed Bool := do
  let h ← allT (all n) fun i => do op 1 (← rate D i (← P.get i)).isSome
  let e ← allT (all n) fun i => allT (all n) fun j => do op 3 (decide (i ≠ j → Disjoint (← P.get i) (← P.get j)))
  let x ← allT (all n) fun i => do
    let (a, b, c, d) ← names D i
    allT [a, b, c, d] fun g => do
      let w ← claims D P i (← op 1 {g})
      let s ← anyT (all n) fun j => do op 2 (decide ((← P.get j) = {g}))
      op 2 (!w || s)
  let y ← allT (all n) fun i => do isClean D P i (← P.get i)
  let z ← allT (all n) fun i => do
    let lo ← isLow D P i
    let a ← D.a.get i
    let s ← anyT (all n) fun j => do
      let mi ← isMild D j
      op 5 (decide (mi = true ∧ (← D.a.get j) = a ∧ (← P.get j) = {a}))
    op 2 (!lo || s)
  op 4 (h && e && x && y && z)
/-- the conditions of Definition 6.1 for the full agent `i` with the blocker `x` and the offer `T` -/
def isFull (F : Fu n m) (i x : Fin n) (T : Finset (Fin m)) : Timed Bool := do
  let B ← P.get i
  let lz ← isLazy D P i
  let q ← isMid D i B
  let cl ← claims D P x T
  let e ← allT (all n) fun j => do op 2 (decide (Disjoint (T \ B) (← P.get j)))
  let y ← isClean D P i T
  let s ← allT (all n) fun j => do
    match ← F.get j with
    | none => op 1 true
    | some (_, T') => op 3 (decide (i ≠ j → Disjoint T T'))
  let w ← isLeader D P x
  let qx ← isMid D x (← P.get x)
  let fx ← F.get x
  op 25 (decide ((lz = true ∨ q = true) ∧ x ≠ i ∧ cl = true ∧ B ⊆ T ∧ (T \ B).card ≤ 1 ∧ e = true ∧ y = true ∧ s = true ∧ (lz = true → T.card = 3) ∧
    (q = true → ¬ w = true ∧ (qx = true → fx.isSome = true))))
def isFullSys (F : Fu n m) : Timed Bool :=
  allT (all n) fun i => do
    match ← F.get i with
    | none => op 1 true
    | some (x, T) => isFull D P F i x T
/-- the three parts of the measure -/
def measure (F : Fu n m) : Timed (ℕ × ℕ × ℕ) := do
  let t ← sumT (all n) fun i => do op 1 ((← rate D i (← P.get i)).getD 0)
  let f ← sumT (all n) fun i => do op 1 (if (← F.get i).isSome then 1 else 0)
  let l ← sumT (all n) fun i => do op 1 (if ← isLazy D P i then 1 else 0)
  return (t, f, l)
/-- `(P', F')` if it is a valid state with a full system and its measure is larger than `μ` -/
def check (μ : ℕ × ℕ × ℕ) (P' : St n m) (F' : Fu n m) : Timed (Option (St n m × Fu n m)) := do
  let y ← isValid D P'
  let f ← isFullSys D P' F'
  let (t, k, l) ← measure D P' F'
  op 12 (if y = true ∧ f = true ∧ (μ.1 < t ∨ (μ.1 = t ∧ (μ.2.1 < k ∨ (μ.2.1 = k ∧ l < μ.2.2)))) then some (P', F') else none)
/-- the owner map `X` if it finishes `P` -/
def finish (X : Tab m (Fin n)) : Timed (Option (Tab m (Fin n))) := do
  let k ← tab n fun i => sumT (all m) fun g => do op 2 (if (← X.get g) = i then 1 else 0)
  let y ← allT (all m) fun g => do
    let o ← X.get g
    allT (all n) fun i => do op 3 (decide (g ∈ (← P.get i) → o = i))
  let z ← allT (all n) fun i => do
    let c ← k.get i
    let b ← anyClaim D P i fun j T => do
      let (a, b, c', d) ← names D j
      let s ← allT [a, b, c', d] fun g => do op 3 (decide (g ∈ T → (← X.get g) = i))
      op 3 (s && decide (T.card < c))
    op 1 !b
  op 2 (if y = true ∧ z = true then some X else none)

end EFX.K4.Run
