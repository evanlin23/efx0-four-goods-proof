import Lean4k.Loading.Final
import Lean4k.Loading.Walks
/-! # Section 6: the set `W`, Definition 6.2 (loadings), the stored goods, walks and gifts -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the set `W`: the leaders and the middle agents that are not full -/
def InW (P : State A G) (F : Sys A G) (w : A) : Prop := I.Leader P w ∨ (I.Middle P w ∧ F w = none)

/-- `s y` is the agent `σ(y)` to which the frozen agent `y` points: it can give its good to `s y` by (T1) -/
def Points (P : State A G) (s : A → A) : Prop := ∀ y, I.Frozen P y → I.Claim (s y) (P (s y)) (P y) ∧
  ((∃ i, I.Low P i ∧ P y = {I.a i}) → I.Low P (s y) ∧ P y = {I.a (s y)})

/-- the data of a loading: the loaded agents `L`, the released agents `R`, the blockers `x`, the offers `T`, and the order `rk` in which the small
agents are loaded -/
structure Ld (A G : Type) where
  L : Finset A
  R : Finset A
  x : A → A
  T : A → Finset G
  rk : A → ℕ

/-- loaded or frozen: the agent points to another agent -/
def Act (P : State A G) (l : Ld A G) (y : A) : Prop := y ∈ l.L ∨ I.Frozen P y
/-- the agent to which `y` **points** -/
def nx (s : A → A) (l : Ld A G) (y : A) : A := if y ∈ l.L then l.x y else s y
/-- the **gift** of an agent that points -/
noncomputable def gift (P : State A G) (l : Ld A G) (y : A) : Finset G :=
  if y ∈ l.R then {I.key P (l.x y)} else if y ∈ l.L then l.T y else P y
/-- `y` **reaches** `z` -/
def Reach (P : State A G) (s : A → A) (l : Ld A G) : A → A → Prop := WReach (nx s l) (I.Act P l)
/-- no walk returns to an agent: every walk stops -/
def Acyc (P : State A G) (s : A → A) (l : Ld A G) : Prop := ∀ y, WStops (nx s l) (I.Act P l) y
/-- `m` **lands on** `j`: it is loaded and not released, and its blocker `j` is soft -/
def Lands (P : State A G) (l : Ld A G) (m j : A) : Prop := m ∈ l.L ∧ m ∉ l.R ∧ l.x m = j ∧ I.Soft P j

/-- (L5) for the walk that begins at `v₁`: all released agents lie on it. If a released agent is soft, then before it there is an agent that is not
soft, and from there on each agent lands on the next one. -/
def L5 (P : State A G) (s : A → A) (l : Ld A G) (v₁ : A) : Prop := ¬ I.Soft P v₁ ∧ ∀ r ∈ l.R, ∃ k,
  (∀ i, i < k → I.Act P l ((nx s l)^[i] v₁)) ∧ (nx s l)^[k] v₁ = r ∧
  (I.Soft P r → ∃ j, j < k ∧ ¬ I.Soft P ((nx s l)^[j] v₁) ∧ ∀ i, j ≤ i → i < k → I.Lands P l ((nx s l)^[i] v₁) ((nx s l)^[i + 1] v₁))

/-- a **loading** (Definition 6.2) -/
structure Load (P : State A G) (F : Sys A G) (s : A → A) (l : Ld A G) : Prop where
  kind : ∀ m ∈ l.L, I.Small P m ∨ I.Lazy P m ∨ I.Middle P m
  rel : l.R ⊆ l.L
  ne : ∀ m ∈ l.L, l.x m ≠ m
  claim : ∀ m ∈ l.L, I.Claim (l.x m) (P (l.x m)) (l.T m)
  sub : ∀ m ∈ l.L, l.T m ⊆ P m ∪ J P
  meets : ∀ m ∈ l.L, ¬ Disjoint (l.T m) (P m)
  /-- (L1) -/
  clean : ∀ m ∈ l.L, I.Clean P m (l.T m)
  cost : ∀ m ∈ l.L, ∀ m' ∈ l.L, m ∉ l.R → m' ∉ l.R → m ≠ m' → Disjoint (l.T m ∩ J P) (l.T m' ∩ J P)
  /-- (L2) -/
  full : ∀ m x T, F m = some (x, T) → m ∈ l.L ∧ m ∉ l.R ∧ l.x m = x ∧ l.T m = T
  half : ∀ m ∈ l.L, m ∉ l.R → I.Middle P m → F m = none → (l.T m ∩ P m).card = 1
  /-- (L3) -/
  order : ∀ m ∈ l.L, I.Small P m → I.Soft P (l.x m) → l.x m ∈ l.L ∧ l.rk (l.x m) < l.rk m
  /-- (L4) -/
  key : ∀ r ∈ l.R, I.InW P F (l.x r) ∧ I.key P (l.x r) ∈ P r
  noK : ∀ r ∈ l.R, I.Leader P (l.x r) → ∀ m ∈ l.L, m ∉ l.R → ¬ I.K (l.x r) ⊂ l.T m
  /-- (L5) -/
  walk : l.R.Nonempty → ∃ v₁, I.L5 P s l v₁

/-- the pile: the leftover goods that nobody stores -/
noncomputable def pile (P : State A G) (H : A → Finset G) : Finset G := J P \ univ.biUnion H

/-- the stored goods, with (H1) and (H2) -/
structure Store (P : State A G) (l : Ld A G) (H : A → Finset G) : Prop where
  sub : ∀ i, H i ⊆ J P
  disj : ∀ i j, i ≠ j → Disjoint (H i) (H j)
  only : ∀ i, i ∉ l.L → H i = ∅
  /-- (H1) -/
  clean : ∀ i, I.Clean P i (P i ∪ H i)
  /-- (H2) -/
  cost : ∀ m ∈ l.L, m ∉ l.R → Disjoint (l.T m) (pile P H)
  small : ∀ m ∈ l.L, m ∉ l.R → I.Small P m → H m = l.T m ∩ J P

/-- a loading with stored goods in which no walk returns to an agent -/
structure Loaded (P : State A G) (F : Sys A G) (s : A → A) (l : Ld A G) (H : A → Finset G) : Prop where
  load : I.Load P F s l
  store : I.Store P l H
  acyc : I.Acyc P s l

/-- what Lemma 7.2, Lemma 7.3 and Proposition 7.4 assume: all full agents (see `Load.full`) and all small agents are loaded -/
structure Ready (P : State A G) (F : Sys A G) (s : A → A) (l : Ld A G) (H : A → Finset G) : Prop extends I.Loaded P F s l H where
  small : ∀ m, I.Small P m → m ∈ l.L

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {H : A → Finset G}
theorem mem_pile (g : G) : g ∈ pile P H ↔ g ∈ J P ∧ ∀ i, g ∉ H i := by simp [pile]
/-- the pointers of the frozen agents exist -/
theorem points_exists (hP : I.Valid P) : ∃ s, I.Points P s := by
  have : ∀ y, ∃ x, I.Frozen P y → I.Claim x (P x) (P y) ∧ ((∃ i, I.Low P i ∧ P y = {I.a i}) → I.Low P x ∧ P y = {I.a x}) := fun y => by
    by_cases h : ∃ i, I.Low P i ∧ P y = {I.a i}
    · obtain ⟨i, h1, h2⟩ := h
      exact ⟨i, fun _ => ⟨h2 ▸ I.low_claim i _ h1.1 (hP.hold i) h1.2, fun _ => ⟨h1, h2⟩⟩⟩
    · by_cases hf : I.Frozen P y
      · obtain ⟨g, h1, x, hx⟩ := hf
        exact ⟨x, fun _ => ⟨h1 ▸ hx, fun h' => absurd h' h⟩⟩
      · exact ⟨y, fun h' => absurd h' hf⟩
  choose s hs using this
  exact ⟨s, hs⟩
theorem Points.ne (hs : I.Points P s) (y : A) (hy : I.Frozen P y) : s y ≠ y := fun e => by
  obtain ⟨g, hg, -⟩ := id hy
  have h1 := (hs y hy).1
  rw [e] at h1
  have h2 : g ∈ P y := by rw [hg]; simp
  exact disjoint_left.1 (I.claim_disj y h1) h2 h2
theorem Load.not_frozen (h : I.Load P F s l) (hP : I.Valid P) (m : A) (hm : m ∈ l.L) : ¬ I.Frozen P m := by
  rcases h.kind m hm with h' | h' | h'
  exacts [h'.1, (hP.two_goods m (.inl h')).1, (hP.two_goods m (.inr h')).1]
/-- every agent to which somebody points has a claim, and it points itself or is a small, lazy or middle agent that is not loaded -/
theorem Load.next_kind (h : I.Load P F s l) (hP : I.Valid P) (hs : I.Points P s) (y : A) (hy : I.Act P l y) :
    nx s l y ≠ y ∧ (∃ T, I.Claim (nx s l y) (P (nx s l y)) T) ∧
    (I.Act P l (nx s l y) ∨ I.Small P (nx s l y) ∨ I.Lazy P (nx s l y) ∨ I.Middle P (nx s l y)) := by
  have h1 : nx s l y ≠ y ∧ ∃ T, I.Claim (nx s l y) (P (nx s l y)) T := by
    unfold nx
    by_cases hl : y ∈ l.L
    · rw [if_pos hl]; exact ⟨h.ne y hl, _, h.claim y hl⟩
    · have hf := hy.resolve_left hl
      rw [if_neg hl]; exact ⟨hs.ne y hf, _, (hs y hf).1⟩
  refine ⟨h1.1, h1.2, ?_⟩
  obtain ⟨T, hT⟩ := h1.2
  rcases hP.kinds _ T hT with h' | h'
  exacts [.inl (.inr h'), .inr h']
/-- if `m` lands on `j`, then `T_m = K_j` -/
theorem Load.land_eq (h : I.Load P F s l) (hP : I.Valid P) (m j : A) (hm : I.Lands P l m j) : l.T m = I.K j := by
  obtain ⟨h1, h2, rfl, h4⟩ := hm
  have h3 := h.claim m h1
  rcases (h4.claim _).1 h3 with h' | h'
  · have := hP.two m (h.not_frozen hP m h1) _ _ h3 (h.sub m h1)
    rw [h'] at this; simp at this
  · exact h'
theorem gift_rel {y : A} (hy : y ∈ l.R) : I.gift P l y = {I.key P (l.x y)} := by simp [gift, hy]
theorem gift_load {y : A} (hy : y ∈ l.L) (hr : y ∉ l.R) : I.gift P l y = l.T y := by simp [gift, hy, hr]
theorem gift_frozen {y : A} (hy : y ∉ l.L) (hr : y ∉ l.R) : I.gift P l y = P y := by simp [gift, hy, hr]
/-- a gift consists of goods of the holding, and of the cost of an agent that is not released -/
theorem Load.gift_sub (h : I.Load P F s l) (y : A) : I.gift P l y ⊆ P y ∪ (l.T y ∩ J P) ∧ (y ∉ l.L ∨ y ∈ l.R → I.gift P l y ⊆ P y) := by
  by_cases hr : y ∈ l.R
  · have : I.gift P l y ⊆ P y := by rw [gift_rel hr]; exact singleton_subset_iff.2 (h.key y hr).2
    exact ⟨this.trans subset_union_left, fun _ => this⟩
  by_cases hl : y ∈ l.L
  · rw [gift_load hl hr]
    refine ⟨fun g hg => ?_, fun h' => absurd (h'.resolve_left (not_not.2 hl)) hr⟩
    rcases mem_union.1 (h.sub y hl hg) with h' | h'
    exacts [mem_union_left _ h', mem_union_right _ (mem_inter.2 ⟨hg, h'⟩)]
  · rw [gift_frozen hl hr]; exact ⟨subset_union_left, fun _ => subset_rfl⟩
/-- gifts of different agents that point are disjoint -/
theorem Load.gift_disj (h : I.Load P F s l) (hP : I.Valid P) (y z : A) (hyz : y ≠ z) : Disjoint (I.gift P l y) (I.gift P l z) := disjoint_left.2 fun g h1 h2 => by
  have key : ∀ y, g ∈ I.gift P l y → g ∈ P y ∨ (y ∈ l.L ∧ y ∉ l.R ∧ g ∈ l.T y ∩ J P) := fun y h1 => by
    by_cases h' : y ∉ l.L ∨ y ∈ l.R
    · exact .inl ((h.gift_sub y).2 h' h1)
    · have h' := not_or.1 h'
      exact (mem_union.1 ((h.gift_sub y).1 h1)).imp id fun h2 => ⟨not_not.1 h'.1, h'.2, h2⟩
  rcases key y h1 with h3 | ⟨h3, h4, h5⟩ <;> rcases key z h2 with h6 | ⟨h6, h7, h8⟩
  · exact hyz (hP.toIsState.uniq h3 h6)
  · exact (mem_J g).1 (mem_inter.1 h8).2 y h3
  · exact (mem_J g).1 (mem_inter.1 h5).2 z h6
  · exact disjoint_left.1 (h.cost y h3 z h6 h4 h7 hyz) h5 h8
/-- (H2): the pile is disjoint from all gifts -/
theorem Loaded.pile_gift (h : I.Loaded P F s l H) (y : A) : Disjoint (I.gift P l y) (pile P H) := by
  by_cases h' : y ∉ l.L ∨ y ∈ l.R
  · exact disjoint_left.2 fun g h1 h2 => (mem_J g).1 ((mem_pile g).1 h2).1 y ((h.load.gift_sub y).2 h' h1)
  · have h' := not_or.1 h'
    rw [gift_load (not_not.1 h'.1) h'.2]; exact h.store.cost y (not_not.1 h'.1) h'.2

end Core
end EFX.K4
