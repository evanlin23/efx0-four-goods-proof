import Lean4k.Run.Tests
/-!
# Section 8: the program, one improvement (frozen)

`improve` finds the allocation that finishes a state, or a state with a larger measure. It goes through the phases of Algorithm 1. At each loading it
tries every ring that a part of a walk of the pointers forms if its last agent gives a set of relevant goods to its first agent (`tryRings`). It does not
decide by the rows of Table 1 which of them is an improvement.
-/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
variable {n m : ℕ}

/-- a loading: the loaded agents, the released agents, the blockers, the offers, and for each good the agent that stores it -/
structure Lo (n m : ℕ) where
  L : Tab n Bool
  R : Tab n Bool
  x : Tab n (Fin n)
  T : St n m
  h : Tab m (Option (Fin n))
/-- what stays the same during one improvement: the state, the full agents, the measure, "nobody is full", the kinds of the agents, the pointers of the
frozen agents, the set `W`, the key goods, and the leftover goods -/
structure Ctx (n m : ℕ) where
  P : St n m
  F : Fu n m
  μ : ℕ × ℕ × ℕ
  noF : Fu n m
  frozen : Tab n Bool
  soft : Tab n Bool
  small : Tab n Bool
  big : Tab n Bool
  mid : Tab n Bool
  s : Tab n (Fin n)
  inW : Tab n Bool
  key : Tab n (Fin m)
  left : Tab m Bool
/-- the result of an improvement: a state with full agents, or an allocation -/
abbrev Out (n m : ℕ) := (St n m × Fu n m) ⊕ Tab m (Fin n)

variable (D : Data n m)

/-! ### Preparation -/

/-- is `i` a low agent with `B = {a_i}`? -/
def lowAt (P : St n m) (B : Finset (Fin m)) (i : Fin n) : Timed Bool := do
  let lo ← isLow D P i
  let a ← D.a.get i
  op 3 (lo && decide (B = {a}))
/-- the agent to which a frozen agent points: a low agent with this top if there is one, and otherwise an agent that wants the good -/
def pointer (P : St n m) (y : Fin n) : Timed (Fin n) := do
  let B ← P.get y
  let i ← findT (all n) (lowAt D P B)
  let j ← findT (all n) fun i => claims D P i B
  op 2 (i.getD (j.getD y))
def smallAt (P : St n m) (frozen : Tab n Bool) (i : Fin n) : Timed Bool := do
  let fr ← frozen.get i
  let e ← anyT (← subs D i) fun T => claims D P i T
  let B ← P.get i
  op 5 (!fr && e && decide (B.card ≤ 1))
def softAt (P : St n m) (small : Tab n Bool) (i : Fin n) : Timed Bool := do
  let sm ← small.get i
  let mi ← isMild D i
  let B ← P.get i
  let b ← D.b.get i
  op 4 (sm && mi && decide (B = {b}))
def bigAt (P : St n m) (mid : Tab n Bool) (i : Fin n) : Timed Bool := do
  let lz ← isLazy D P i
  let q ← mid.get i
  op 1 (lz || q)
def inWAt (P : St n m) (F : Fu n m) (mid : Tab n Bool) (i : Fin n) : Timed Bool := do
  let w ← isLeader D P i
  let q ← mid.get i
  let f ← F.get i
  op 3 (w || (q && f.isNone))
def keyAt (P : St n m) (i : Fin n) : Timed (Fin m) := do
  let a ← D.a.get i
  let b ← D.b.get i
  let B ← P.get i
  op 2 (if a ∈ B then b else a)
def prepare (P : St n m) (F : Fu n m) (μ : ℕ × ℕ × ℕ) (noF : Fu n m) : Timed (Ctx n m) := do
  let frozen ← tab n (isFrozen D P)
  let small ← tab n (smallAt D P frozen)
  let soft ← tab n (softAt D P small)
  let mid ← tab n fun i => do isMid D i (← P.get i)
  let big ← tab n (bigAt D P mid)
  let s ← tab n (pointer D P)
  let inW ← tab n (inWAt D P F mid)
  let key ← tab n (keyAt D P)
  let left ← tab m (isLeft P)
  return ⟨P, F, μ, noF, frozen, soft, small, big, mid, s, inW, key, left⟩

variable (c : Ctx n m)

/-! ### Walks and rings -/

/-- the agent to which `y` points -/
def next (l : Lo n m) (y : Fin n) : Timed (Fin n) := do
  let z ← l.x.get y
  let z' ← c.s.get y
  let i ← l.L.get y
  op 1 (if i then z else z')
def giftOf (l : Lo n m) (y : Fin n) : Timed (Finset (Fin m)) := do
  let k ← c.key.get (← l.x.get y)
  let T ← l.T.get y
  let B ← c.P.get y
  let r ← l.R.get y
  let i ← l.L.get y
  op 3 (if r then {k} else if i then T else B)
/-- the first `n` agents of the walk from `y` -/
def walk (l : Lo n m) (y : Fin n) : Timed (Tab n (Fin n)) := do
  let W ← tab n fun _ => pure y
  let p ← loopT (all n) (W, y) fun p i => do
    let W ← p.1.set i p.2
    let z ← next c l p.2
    return (W, z)
  return p.1
/-- the new holding of `x` if it receives `S` and gives `H` -/
def holding (x : Fin n) (S H : Finset (Fin m)) : Timed (Finset (Fin m)) := do
  let cl ← claims D c.P x S
  let q ← c.mid.get x
  let k ← c.key.get x
  let B ← c.P.get x
  let (a, b, c', d) ← names D x
  op 10 (if cl = false ∧ q = true then {k, if a ∈ B \ H then a else if b ∈ B \ H then b else if c' ∈ B \ H then c' else d} else S)
/-- the state after the trade of the agents `W 0, …, W k`, in which `W k` gives `S₀` to `W 0`. If `e` is true, then the middle agents get whole
claims. -/
def ring (l : Lo n m) (W : Tab n (Fin n)) (S₀ : Finset (Fin m)) (k : Fin n) (e : Bool) : Timed (St n m) :=
  tab n fun x => do
    let i ← findT (all n) fun i => do op 3 (decide (i ≤ k ∧ (← W.get i) = x))
    let B ← c.P.get x
    match i with
    | none => return B
    | some i => do
      let q ← c.mid.get x
      let R ← rel D x
      let S ← giftOf c l (← W.get ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
      let H ← giftOf c l x
      let N ← holding D c x (if i.1 = 0 then S₀ else S) (if i = k then S₀ else H)
      op 7 (if e = true ∧ q = true then R \ B else N)
/-- all rings of the loading `l`, with and without whole claims, and with no full agents, with the old full agents, or with one more full agent, the
first agent of the ring, that has the blocker and the offer `o` -/
def tryRings (l : Lo n m) (o : Option (Fin n × Finset (Fin m))) : Timed (Option (St n m × Fu n m)) :=
  tryT (all n) fun y => do
    let W ← walk c l y
    let S ← subs D y
    let F' ← c.F.set y o
    tryT (all n) fun k => tryT S fun S₀ => do
      let Q ← ring D c l W S₀ k false
      let Q' ← ring D c l W S₀ k true
      orT (check D c.μ Q c.noF) (orT (check D c.μ Q' c.noF) (orT (check D c.μ Q c.F) (check D c.μ Q F')))

/-! ### Offers -/

/-- the table of the pile -/
def pileOf (l : Lo n m) : Timed (Tab m Bool) :=
  tab m fun g => do
    let f ← c.left.get g
    let o ← l.h.get g
    op 2 (f && o.isNone)
/-- the agent that holds or stores `g`, or `z` -/
def ownerOf (P : St n m) (h : Tab m (Option (Fin n))) (g : Fin m) (z : Fin n) : Timed (Fin n) := do
  let i ← findT (all n) fun i => do op 1 (decide (g ∈ (← P.get i)))
  op 2 (i.getD ((← h.get g).getD z))
/-- the claims `T` of the agents `x ≠ i` with `q x T` that have the fewest goods: one of them -/
def least (i : Fin n) (q : Fin n → Finset (Fin m) → Timed Bool) : Timed (Option (Fin n × Finset (Fin m))) :=
  loopT (all n) none fun r x => do
    loopT (← subs D x) r fun r T => do
      let y ← claims D c.P x T
      let z ← q x T
      op 8 (if x ≠ i ∧ y = true ∧ z = true ∧ (∀ p ∈ r, T.card < p.2.card) then some (x, T) else r)
/-- is `T`, a set of relevant goods of `x`, strictly contained in the set of the `k` goods for which `q` is true? -/
def inside (q : Fin m → Timed Bool) (k : ℕ) (x : Fin n) (T : Finset (Fin m)) : Timed Bool := do
  let (a, b, c, d) ← names D x
  let y ← allT [a, b, c, d] fun g => do
    let r ← q g
    op 3 (!decide (g ∈ T) || r)
  op 3 (y && decide (T.card < k))
/-- the loading in which only the full agents are loaded -/
def fullLoad : Timed (Lo n m) := do
  let L ← tab n fun i => do op 1 (← c.F.get i).isSome
  let R ← tab n fun _ => pure false
  let x ← tab n fun i => do op 2 (((← c.F.get i).map Prod.fst).getD i)
  let T ← tab n fun i => do op 2 (((← c.F.get i).map Prod.snd).getD ∅)
  let h ← tab m fun g => do
    let i ← findT (all n) fun i => do op 1 (decide (g ∈ (← T.get i)))
    op 1 (if ← c.left.get g then i else none)
  return ⟨L, R, x, T, h⟩
/-- the allocation in which the small agent `y` takes the pile, and every soft agent `j` whose `K_j` is strictly contained in the bundle of `y` takes one
good of it that no such agent before `j` takes -/
def restOf (l : Lo n m) (y : Fin n) : Timed (Tab m (Fin n)) := do
  let Z ← pileOf c l
  let k ← sumT (all m) fun g => do
    let z ← Z.get g
    op 1 (if z then 1 else 0)
  let B ← c.P.get y
  let t ← tab n fun j => do
    let c' ← D.c.get j
    let d ← D.d.get j
    let so ← c.soft.get j
    let lo ← l.L.get j
    let z ← Z.get c'
    let w ← Z.get d
    op 14 (decide (j ≠ y ∧ so = true ∧ ¬ lo = true ∧ (c' ∈ B ∨ z = true) ∧ (d ∈ B ∨ w = true) ∧ 2 < B.card + k))
  let q ← tab n fun j => do
    let c' ← D.c.get j
    let d ← D.d.get j
    let z ← Z.get c'
    op 1 (if z then c' else d)
  tab m fun g => do
    let j ← findT (all n) fun j => do
      let u ← t.get j
      let w ← q.get j
      op 2 (u && decide (w = g))
    ownerOf c.P l.h g (← op 1 (j.getD y))
/-- a smallest claim of another agent that is strictly contained in the bundle of `y`, and in `{b, c, d}` if `y` is soft and has `c` and `d` -/
def offerSmall (X : Tab m (Fin n)) (y : Fin n) : Timed (Option (Fin n × Finset (Fin m))) := do
  let k ← sumT (all m) fun g => do
    let o ← X.get g
    op 1 (if o = y then 1 else 0)
  let (_, b, c', d) ← names D y
  let so ← c.soft.get y
  let u ← X.get c'
  let w ← X.get d
  least D c y fun x T => do
    let i ← inside D (fun g => do
      let o ← X.get g
      op 1 (decide (o = y))) k x T
    op 10 (i && decide (so = true → u = y ∧ w = y → T ⊂ {b, c', d}))
/-- `y` is loaded with the blocker `x` and the offer `T` -/
def addTo (l : Lo n m) (y x : Fin n) (T : Finset (Fin m)) : Timed (Lo n m) := do
  let L ← l.L.set y true
  let x' ← l.x.set y x
  let T' ← l.T.set y T
  return ⟨L, l.R, x', T', l.h⟩
/-- `y` stores the leftover goods of `T` -/
def storeTo (l : Lo n m) (y : Fin n) (T : Finset (Fin m)) : Timed (Lo n m) := do
  let h ← tab m fun g => do
    let o ← l.h.get g
    let f ← c.left.get g
    op 3 (if f && decide (g ∈ T) then some y else o)
  return ⟨l.L, l.R, l.x, l.T, h⟩
/-- the small agent `y` is loaded if it is not loaded yet -/
def loadSmall (r : Out n m ⊕ Lo n m) (y : Fin n) : Timed (Out n m ⊕ Lo n m) := do
  match r with
  | .inl o => return .inl o
  | .inr l => do
    let sm ← c.small.get y
    let lo ← l.L.get y
    let r ← op 2 (!sm || lo)
    if r then return .inr l
    else do
      let X ← restOf D c l y
      match ← finish D c.P X with
      | some X => return .inl (.inr X)
      | none => do
        match ← offerSmall D c X y with
        | none => return .inr l
        | some (x, T) => do
          let l' ← storeTo c (← addTo l y x T) y T
          match ← tryRings D c l' none with
          | some C => return .inl (.inl C)
          | none => return .inr l'

/-- the goods that `v` takes from the pile `Z` one after another until its bundle has a blocker: these goods, their number, and the last one if there is
a blocker -/
def takeGoods (Z : Tab m Bool) (v : Fin n) : Timed (Tab m Bool × ℕ × Option (Fin m)) := do
  let B ← c.P.get v
  let U ← tab m fun _ => pure false
  loopT (all m) (U, 0, none) fun r g => do
    let z ← Z.get g
    let e ← op 3 (r.2.2.isSome || !z)
    if e then return r
    else do
      let U ← r.1.set g true
      let k ← op 1 (r.2.1 + 1)
      let k' ← op 2 (B.card + k)
      let b ← anyClaim D c.P v fun x T => inside D (fun g => do
        let u ← U.get g
        op 2 (decide (g ∈ B) || u)) k' x T
      return (U, k, if b then some g else none)
/-- a smallest claim of another agent that is strictly contained in the bundle of `v` with the `k` goods `U` -/
def offerBig (U : Tab m Bool) (k : ℕ) (v : Fin n) : Timed (Option (Fin n × Finset (Fin m))) := do
  let B ← c.P.get v
  let k' ← op 2 (B.card + k)
  least D c v fun x T => inside D (fun g => do
    let u ← U.get g
    op 2 (decide (g ∈ B) || u)) k' x T
/-- in the loading `l`, in which `v` is loaded, the agent before the first agent of `W` after `v` on the walk from `v` is released. It gives the goods that
it stores back to the pile and stores `g`, and `v` stores the other goods of `U`. The second result is the end of the walk. -/
def release (l : Lo n m) (v : Fin n) (U : Tab m Bool) (g : Fin m) : Timed (Option (Lo n m × Fin n)) := do
  let W ← walk c l v
  let i ← findT (all n) fun i => do
    let y ← W.get i
    let w ← c.inW.get y
    op 2 (decide (i.1 ≠ 0) && w)
  let j ← findT (all n) fun i => do
    let y ← W.get i
    let lo ← l.L.get y
    let f ← c.frozen.get y
    op 2 !(lo || f)
  match i, j with
  | some i, some j => do
    let y ← W.get (← op 1 ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩)
    let v' ← W.get j
    let R ← l.R.set y true
    let h ← tab m fun g' => do
      let o ← l.h.get g'
      let u ← U.get g'
      op 7 (if g' = g then (if y = v then none else some y) else if u then some v else if o = some y then none else o)
    return some (⟨l.L, R, l.x, l.T, h⟩, v')
  | _, _ => return none
/-- the lazy or middle agent `v` is loaded, an agent is released, and the next agent is the end of the walk -/
def loadBig (r : Out n m ⊕ (Lo n m × Fin n)) (_ : Fin n) : Timed (Out n m ⊕ (Lo n m × Fin n)) := do
  match r with
  | .inl o => return .inl o
  | .inr (l, v) => do
    let Z ← pileOf c l
    let (U, k, e) ← takeGoods D c Z v
    match e with
    | none => do
      let X ← tab m fun g => ownerOf c.P l.h g v
      match ← finish D c.P X with
      | some X => return .inl (.inr X)
      | none => return .inr (l, v)
    | some g => do
      match ← offerBig D c U k v with
      | none => return .inr (l, v)
      | some (x, T) => do
        let F' ← c.F.set v (some (x, T))
        match ← orT (check D c.μ c.P F') (tryRings D c l (some (x, T))) with
        | some C => return .inl (.inl C)
        | none => do
          match ← release c (← addTo l v x T) v U g with
          | some p => return .inr p
          | none => return .inr (l, v)

/-! ### One improvement -/

/-- Row 1 of Table 1 -/
def tryAlone (P : St n m) (μ : ℕ × ℕ × ℕ) (noF : Fu n m) : Timed (Option (St n m × Fu n m)) :=
  tryT (all n) fun i => do tryT (← subs D i) fun T => do check D μ (← P.set i T) noF
/-- the phases of Algorithm 1 after line 3 -/
def phases (z : Fin n) : Timed (Option (Out n m)) := do
  let l ← fullLoad c
  match ← tryRings D c l none with
  | some C => return some (.inl C)
  | none => do
    match ← loopT (all n) (.inr l) (loadSmall D c) with
    | .inl o => return some o
    | .inr l => do
      match ← findT (all n) fun v => do
          let b ← c.big.get v
          let lo ← l.L.get v
          op 2 (b && !lo) with
      | none => do
        let h ← tab m fun _ => pure none
        let X ← tab m fun g => ownerOf c.P h g z
        op 1 ((← finish D c.P X).map .inr)
      | some v => do
        match ← loopT (all n) (.inr (l, v)) (loadBig D c) with
        | .inl o => return some o
        | .inr _ => return none
/-- one improvement of the state `P` with the full agents `F`, or an allocation that finishes it -/
def improve (z : Fin n) (P : St n m) (F : Fu n m) : Timed (Option (Out n m)) := do
  let μ ← measure D P F
  let noF ← tab n fun _ => pure none
  match ← tryAlone D P μ noF with
  | some C => return some (.inl C)
  | none => do
    let c ← prepare D P F μ noF
    phases D c z
/-- at most `k` improvements -/
def rounds (z : Fin n) : ℕ → St n m → Fu n m → Timed (Option (Tab m (Fin n)))
  | 0, _, _ => pure none
  | k + 1, P, F => do
    let _ ← op 1 ()
    match ← improve D z P F with
    | none => pure none
    | some (.inr X) => pure (some X)
    | some (.inl C) => rounds z k C.1 C.2

end EFX.K4.Run
