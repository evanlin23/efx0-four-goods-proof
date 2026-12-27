import Lean4k.Key.Survive
import Lean4k.Exchanges.Loose
/-!
# Loading: the definitions (Definitions 6.1 to 6.3)

A loading of the paper is split into two parts. `Load` has the loaded and the released agents, the exits and the edges, with the conditions (L2) to
(L6) that do not speak of the held goods. `Hold` has the held goods, with (L1) and the rest of (L2) to (L4). Walks and runs use only `Load`.
-/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-! ### Walks in general, along `f` and through agents with `act` -/
section
variable {A : Type} (f : A → A) (act : A → Prop)

def WReach (x y : A) : Prop := ∃ n, (∀ i, i < n → act (f^[i] x)) ∧ f^[n] x = y
def WStops (x : A) : Prop := ∃ n, (∀ i, i < n → act (f^[i] x)) ∧ ¬ act (f^[n] x)

variable {f act}
theorem WReach.refl (x : A) : WReach f act x x := ⟨0, by simp, rfl⟩
theorem WReach.step {x y : A} (h : WReach f act x y) (hy : act y) : WReach f act x (f y) := by
  obtain ⟨n, h1, rfl⟩ := h
  refine ⟨n + 1, fun i hi => ?_, Function.iterate_succ_apply' f n x⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
  exacts [h1 i h, hy]
theorem WReach.trans {x y z : A} (h : WReach f act x y) (h' : WReach f act y z) : WReach f act x z := by
  obtain ⟨n, h1, rfl⟩ := h
  obtain ⟨m, h2, rfl⟩ := h'
  refine ⟨m + n, fun i hi => ?_, Function.iterate_add_apply f m n x⟩
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega)
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
theorem WReach.head {x y : A} (hx : act x) (h : WReach f act (f x) y) : WReach f act x y := ((WReach.refl x).step hx).trans h

/-- an agent that is not the last one of a walk that stops -/
theorem WReach.idx {x z : A} (n : ℕ) (hn : ¬ act (f^[n] x)) (h : WReach f act x z) : ∃ i, i ≤ n ∧ f^[i] x = z := by
  obtain ⟨m, h1, e⟩ := h
  exact ⟨m, by by_contra hc; exact hn (h1 n (by omega)), e⟩

theorem WReach.end {x y v : A} (h : WReach f act x v) (hv : ¬ act v) (h' : WReach f act x y) : WReach f act y v := by
  obtain ⟨n, h1, rfl⟩ := h
  obtain ⟨i, hi, rfl⟩ := h'.idx n hv
  refine ⟨n - i, fun j hj => ?_, ?_⟩
  · rw [← Function.iterate_add_apply]; exact h1 _ (by omega)
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]

theorem WStops.end {x : A} (h : WStops f act x) : ∃ v, WReach f act x v ∧ ¬ act v := by
  obtain ⟨n, h1, h2⟩ := h; exact ⟨_, ⟨n, h1, rfl⟩, h2⟩
theorem WReach.stops {x v : A} (h : WReach f act x v) (hv : ¬ act v) : WStops f act x := by
  obtain ⟨n, h1, rfl⟩ := h; exact ⟨n, h1, hv⟩

/-- a walk that stops does not return -/
theorem WStops.irr {x : A} (h : WStops f act x) (hx : act x) : ¬ WReach f act (f x) x := fun h' => by
  obtain ⟨n, _, h2⟩ := h
  obtain ⟨m, h3, h4⟩ := h'
  have e : Function.IsPeriodicPt f (m + 1) x := by
    show f^[m + 1] x = x
    rw [Function.iterate_succ_apply]; exact h4
  refine h2 ?_
  rw [← e.iterate_mod_apply n]
  have hlt : n % (m + 1) < m + 1 := Nat.mod_lt n (Nat.succ_pos m)
  generalize n % (m + 1) = q at hlt ⊢
  cases q with
  | zero => exact hx
  | succ k => rw [Function.iterate_succ_apply]; exact h3 k (by omega)

/-- one more agent `v` goes on: the old walks are still walks -/
theorem WReach.mono {f' : A → A} {act' : A → Prop} {v x y : A} (hv : ¬ act v) (hag : ∀ y, y ≠ v → f' y = f y ∧ (act' y ↔ act y))
    (h : WReach f act x y) : WReach f' act' x y := by
  obtain ⟨n, h1, rfl⟩ := h
  have key : ∀ i, i ≤ n → f'^[i] x = f^[i] x := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      exact (hag _ fun e => hv (e ▸ h1 i (by omega))).1
  refine ⟨n, fun i hi => ?_, key n le_rfl⟩
  rw [key i hi.le]
  exact (hag _ fun e => hv (e ▸ h1 i hi)).2.2 (h1 i hi)

/-- if the walk from the new next agent of `v` does not come to `v`, then the new walks stop as well -/
theorem WStops.add {f' : A → A} {act' : A → Prop} {v : A} (h : ∀ x, WStops f act x) (hv : ¬ act v)
    (hag : ∀ y, y ≠ v → f' y = f y ∧ (act' y ↔ act y)) (hav : act' v) (hr : ¬ WReach f act (f' v) v) (x : A) : WStops f' act' x := by
  have h1 : ∀ x, ¬ WReach f act x v → WStops f' act' x := fun x hx => by
    obtain ⟨e, h1, h2⟩ := (h x).end
    exact (h1.mono hv hag).stops fun h' => h2 ((hag e fun h => hx (h ▸ h1)).2.1 h')
  by_cases hx : WReach f act x v
  · obtain ⟨e, h2, h3⟩ := (h1 _ hr).end
    exact (((hx.mono hv hag).step hav).trans h2).stops h3
  · exact h1 x hx
end

variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- **full agents**: the smallest set that contains the agents with a commit in `C`, and all lazy agents and pair agents whose base is an
edge of an agent that is neither a leader nor a pair agent outside the set -/
inductive Full (P : State A G) (C : A → Option (A × G)) : A → Prop
  | com (m : A) : C m ≠ none → Full P C m
  | base (m x : A) : (I.Lazy P m ∨ I.Pair P m) → I.IsEdge x (P x) (P m) → ¬ I.Leader P x → (I.Pair P x → Full P C x) → Full P C m

/-- **main agents**: the lazy agents and pair agents that are not full -/
def Main (P : State A G) (C : A → Option (A × G)) (v : A) : Prop := (I.Lazy P v ∨ I.Pair P v) ∧ ¬ I.Full P C v
/-- **modest agents**: leaders, and pair agents that are not full -/
def Modest (P : State A G) (C : A → Option (A × G)) (w : A) : Prop := I.Leader P w ∨ (I.Pair P w ∧ ¬ I.Full P C w)
open Classical in
/-- the good `t_w` of a modest agent -/
noncomputable def tm (P : State A G) (w : A) : G := if I.Pair P w then I.tq P w else I.b w

/-- the data of a loading: the loaded agents `L`, the released agents `R`, the exits `ex`, the edges `T`, and the order `rk` of the loaded agents -/
structure Ld (A G : Type) where
  L : Finset A
  R : Finset A
  ex : A → A
  T : A → Finset G
  rk : A → ℕ

/-- **loadings**, the part without the held goods. The cost of `m` is `T m ∩ J`. -/
structure Load (P : State A G) (C : A → Option (A × G)) (l : Ld A G) : Prop where
  kind : ∀ m ∈ l.L, I.Small P m ∨ I.Lazy P m ∨ I.Pair P m
  rel : l.R ⊆ l.L
  ne : ∀ m ∈ l.L, l.ex m ≠ m
  edge : ∀ m ∈ l.L, I.IsEdge (l.ex m) (P (l.ex m)) (l.T m)
  sub : ∀ m ∈ l.L, l.T m ⊆ P m ∪ J P
  meet : ∀ m ∈ l.L, ∃ g ∈ l.T m, g ∈ P m
  min : ∀ m ∈ l.L, ∀ y T, y ≠ m → I.IsEdge y (P y) T → ¬ T ⊂ l.T m
  /-- (L2) for the costs -/
  cost : ∀ m ∈ l.L, ∀ m' ∈ l.L, m ∉ l.R → m' ∉ l.R → m ≠ m' → Disjoint (l.T m ∩ J P) (l.T m' ∩ J P)
  /-- (L3) -/
  full : ∀ m, I.Full P C m → m ∈ l.L ∧ m ∉ l.R ∧ (∀ x e, C m = some (x, e) → l.ex m = x ∧ l.T m = insert e (P m)) ∧
    (C m = none → ¬ I.Modest P C (l.ex m) ∧ l.T m = P m)
  /-- (L4) -/
  small : ∀ m ∈ l.L, I.Small P m → m ∉ l.R → P m ⊆ l.T m ∧ (I.Soft P (l.ex m) → l.ex m ∈ l.L ∧ l.rk (l.ex m) < l.rk m)
  /-- (L5) -/
  rels : ∀ m ∈ l.R, I.Modest P C (l.ex m) ∧ I.tm P (l.ex m) ∈ P m ∧
    (I.Leader P (l.ex m) → ∀ m' ∈ l.L, m' ∉ l.R → ¬ I.K (l.ex m) ⊂ l.T m')
  /-- (L6) -/
  pair : ∀ m ∈ l.L, I.Main P C m → I.Pair P m → m ∉ l.R → (l.T m ∩ P m).card = 1

/-- the goods `H i` that the agents **hold** in a loading -/
structure Hold (P : State A G) (C : A → Option (A × G)) (l : Ld A G) (H : A → Finset G) : Prop where
  sub : ∀ i, H i ⊆ J P
  disj : ∀ i j, i ≠ j → Disjoint (H i) (H j)
  /-- (L1) -/
  l1 : ∀ i y T, y ≠ i → I.IsEdge y (P y) T → ¬ T ⊂ P i ∪ H i
  out : ∀ i, i ∉ l.L → H i = ∅
  /-- (L2): the costs are disjoint from the pile -/
  cov : ∀ m ∈ l.L, m ∉ l.R → ∀ g ∈ l.T m ∩ J P, ∃ i, g ∈ H i
  /-- (L3) and (L4) -/
  full : ∀ m, I.Full P C m → H m = l.T m ∩ J P
  small : ∀ m ∈ l.L, I.Small P m → m ∉ l.R → H m = l.T m ∩ J P

/-- the **pile**: the loose goods that nobody holds -/
noncomputable def pile (P : State A G) (H : A → Finset G) : Finset G := (J P).filter fun g => ∀ i, g ∉ H i

theorem mem_pile (P : State A G) (H : A → Finset G) (g : G) : g ∈ pile P H ↔ g ∈ J P ∧ ∀ i, g ∉ H i := by simp [pile]

/-- loaded or frozen -/
def Act (P : State A G) (l : Ld A G) (y : A) : Prop := y ∈ l.L ∨ I.Frozen P y
/-- the next agent on a **walk**: the exit of a loaded agent, and `s(y)` for a frozen agent `y` -/
def nx (s : A → A) (l : Ld A G) (y : A) : A := if y ∈ l.L then l.ex y else s y
/-- the **gift** of an agent on a walk -/
noncomputable def gift (P : State A G) (l : Ld A G) (y : A) : Finset G :=
  if y ∈ l.R then {I.tm P (l.ex y)} else if y ∈ l.L then l.T y else P y
/-- `x` **reaches** `y` -/
def Reach (P : State A G) (s : A → A) (l : Ld A G) : A → A → Prop := WReach (nx s l) (I.Act P l)
/-- no walk returns: every walk stops -/
def Acyc (P : State A G) (s : A → A) (l : Ld A G) : Prop := ∀ x, WStops (nx s l) (I.Act P l) x

end Core
end EFX.K4
