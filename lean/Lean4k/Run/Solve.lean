import Lean4k.Run.Search
import Mathlib.Data.Fin.Tuple.Basic
/-!
# Section 8: the program, the start state, the reduction and the whole algorithm (frozen)

`solve` gives the allocation, and `(solve I hn).steps` is the number of steps.
-/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
variable {n m : ℕ}

/-- the start state of Section 2.3: for each top of a mild agent one of these agents takes it, and then every other agent takes the best of its relevant
goods that is left -/
def start (D : Data n m) : Timed (St n m) := do
  let P ← tab n fun _ => pure (∅ : Finset (Fin m))
  let t ← tab m fun _ => pure false
  let e ← tab n fun _ => pure false
  let (P, t, e) ← loopT (all n) (P, t, e) fun (P, t, e) i => do
    let mi ← isMild D i
    let a ← D.a.get i
    let u ← t.get a
    let f ← op 2 (mi && !u)
    if f then return (← P.set i (← op 1 {a}), ← t.set a true, ← e.set i true) else return (P, t, e)
  let (P, _) ← loopT (all n) (P, t) fun (P, t) i => do
    let (a, b, c, d) ← names D i
    let g ← findT [a, b, c, d] fun g => do op 1 !(← t.get g)
    match (if ← e.get i then none else g) with
    | none => return (P, t)
    | some g => return (← P.set i (← op 1 {g}), ← t.set g true)
  return P
/-- a reduced instance: from the start state at most `(6n+1)(n+1)n` improvements -/
def solveCore (D : Data n m) (z : Fin n) : Timed (Tab m (Fin n)) := do
  let P ← start D
  let F ← tab n fun _ => pure none
  let k ← op 5 ((6 * n + 1) * (n + 1) * n)
  let d ← tab m fun _ => pure z
  op 1 ((← rounds D z k P F).getD d)

/-! ### The reduction -/

/-- the best good for the values `w` that is not in `S`: the first one with the largest value -/
def best (w : Tab m ℕ) (S : Finset (Fin m)) (z : Fin m) : Timed (Fin m) := do
  let r ← loopT (all m) none fun (r : Option (Fin m × ℕ)) g => do
    let x ← w.get g
    op 4 (if g ∉ S ∧ (∀ p ∈ r, p.2 < x) then some (g, x) else r)
  op 2 ((r.map Prod.fst).getD z)
/-- four goods that are worth nothing are added, and each agent gets the names of its four best goods. The new value of these goods is 16 times the old
one plus 8, 4, 2 and 1. All other goods are worth nothing. -/
def pad (v : Tab n (Tab m ℕ)) : Timed (Data n (m + 4)) := do
  let w ← tab n fun i => do
    let r ← v.get i
    tab (m + 4) fun g => if h : g.1 < m then do op 1 (← r.get ⟨g.1, h⟩) else op 1 0
  let z : Fin (m + 4) := ⟨m, by omega⟩
  let a ← tab n fun i => do best (← w.get i) ∅ z
  let b ← tab n fun i => do best (← w.get i) (← op 1 {← a.get i}) z
  let c ← tab n fun i => do best (← w.get i) (← op 2 {← a.get i, ← b.get i}) z
  let d ← tab n fun i => do best (← w.get i) (← op 3 {← a.get i, ← b.get i, ← c.get i}) z
  let u ← tab n fun i => do
    let r ← w.get i
    let a ← a.get i
    let b ← b.get i
    let c ← c.get i
    let d ← d.get i
    tab (m + 4) fun g => do
      let x ← r.get g
      op 9 (if g = a then 16 * x + 8 else if g = b then 16 * x + 4 else if g = c then 16 * x + 2 else if g = d then 16 * x + 1 else 0)
  return ⟨u, a, b, c, d⟩
/-- a good that is worth at least all other goods together, if there is one -/
def heavy (r : Tab m ℕ) : Timed (Option (Fin m)) := do
  let t ← sumT (all m) fun g => r.get g
  findT (all m) fun g => do op 2 (decide (t ≤ 2 * (← r.get g)))
/-- the reduction of Lemma 3.1. An agent for which some good is worth at least all other goods together takes this good and leaves. -/
def solveTab : (n m : ℕ) → 0 < n → Tab n (Tab m ℕ) → Timed (Tab m (Fin n))
  | 0, _, h, _ => absurd h (lt_irrefl 0)
  | n + 1, 0, _, _ => tab 0 fun _ => pure 0
  | 1, m + 1, _, _ => tab (m + 1) fun _ => pure 0
  | n + 2, m + 1, _, v => do
    let e ← tab (n + 2) fun i => do heavy (← v.get i)
    let i ← findT (all (n + 2)) fun i => do op 1 (← e.get i).isSome
    match i with
    | none => do
      let X ← solveCore (← pad v) 0
      tab (m + 1) fun g => X.get ⟨g.1, by omega⟩
    | some i => do
      let g ← op 1 ((← e.get i).getD 0)
      let v' ← tab (n + 1) fun j => do
        let r ← op 2 (i.succAbove j)
        let r ← v.get r
        tab m fun h => do
          let h ← op 2 (g.succAbove h)
          r.get h
      let X ← solveTab (n + 1) m (Nat.succ_pos n) v'
      tab (m + 1) fun h => do
        op 6 (Fin.insertNth (α := fun _ => Fin (n + 2)) g i (fun h => i.succAbove (X h)) h)
/-- **the algorithm** for an instance of the model -/
def solve (I : EFX.Inst) (hn : 0 < I.n) : Timed (Tab I.m (Fin I.n)) := do
  let v ← tab I.n fun i => tab I.m fun g => op 1 (I.v i g)
  solveTab I.n I.m hn v

end EFX.K4.Run
