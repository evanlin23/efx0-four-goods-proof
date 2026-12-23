import Lean4k.S8.Load
/-! # The held goods and the invariants -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- who holds the goods of `J` that are set aside -/
structure Hold (P : State A G) (L : Ld A G) (hb : A → Finset G) : Prop where
  sub : ∀ i, hb i ⊆ J P
  dj : ∀ i j, i ≠ j → Disjoint (hb i) (hb j)
  fr : ∀ i, hb i ≠ ∅ → I.Free P i
  ok : ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P i ∪ hb i
  cov : ∀ m, ∀ g ∈ L.cost m, ∃ i, g ∈ hb i
  /-- agents of `S` and soft agents hold their own cost -/
  own : ∀ m α, L.σ m = some α → m ∉ L.Ch → I.InS P m ∨ I.Soft P m → hb m = α.D
  /-- nothing is held in the zone of an agent that is not loaded -/
  un : ∀ u, I.InU P u → L.σ u = none → ∀ i, I.Desc P u i → hb i = ∅

/-- the pile -/
noncomputable def pile (P : State A G) (hb : A → Finset G) : Finset G := J P \ univ.biUnion hb

structure Inv {P : State A G} {C : A → Option A} (F : I.Frame P C) (L : Ld A G) (hb : A → Finset G) : Prop where
  ok : L.Ok I F
  hold : I.Hold P L hb
  acyc : L.Acyc I F
  chs : L.Chs I P fun _ => False
  gj : ∀ g ∈ I.comGoods P C, ∃ i, g ∈ hb i

/-- the invariants of the path; `v` is the present main -/
structure PInv {P : State A G} {C : A → Option A} (F : I.Frame P C) (L : Ld A G) (hb : A → Finset G) (v : A) : Prop extends I.Inv F L hb where
  soft : ∀ j, I.Soft P j → (L.σ j).isSome
  lz : I.Lazy P v
  un : L.σ v = none
  rc : ∀ l ∈ L.Ch, L.Reach I F l v

theorem pile_facts (P : State A G) (C : A → Option A) (F : I.Frame P C) (L : Ld A G) (hb : A → Finset G) (h : I.Inv F L hb) :
    pile P hb ⊆ I.GJ P C ∧ (∀ m, Disjoint (pile P hb) (L.cost m)) ∧ ∀ g ∈ J P, g ∈ pile P hb ∨ ∃ i, g ∈ hb i := by
  have hp : ∀ g i, g ∈ pile P hb → g ∉ hb i := fun g i hg hi => (mem_sdiff.1 hg).2 (mem_biUnion.2 ⟨i, mem_univ i, hi⟩)
  refine ⟨fun g hg => mem_sdiff.2 ⟨(mem_sdiff.1 hg).1, fun hc => ?_⟩, fun m => disjoint_left.2 fun g hg hc => ?_, fun g hg => ?_⟩
  · obtain ⟨i, hi⟩ := h.gj g hc; exact hp g i hg hi
  · obtain ⟨i, hi⟩ := h.hold.cov m g hc; exact hp g i hg hi
  · by_cases hc : g ∈ univ.biUnion hb
    · obtain ⟨i, _, hi⟩ := mem_biUnion.1 hc; exact Or.inr ⟨i, hi⟩
    · exact Or.inl (mem_sdiff.2 ⟨hg, hc⟩)

end Core
end EFX.K4
