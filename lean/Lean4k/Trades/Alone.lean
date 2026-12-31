import Lean4k.Trades.Change
import Lean4k.Key.Defs
/-! # Section 5: Lemma 5.2 (one agent alone), and what the choice of the state means

The paper takes a valid state with the largest total score. Section 8 remarks that the proof only needs that no change of Table 1 is an improvement.
The lemmas are stated for states with `NoGain` (valid, and Row 1 is not possible) and for one trade that does not raise the total score. -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- Row 1 of Table 1 is not possible -/
def NoOwn (P : State A G) : Prop := ∀ m T, ¬ I.Frozen P m → T ⊆ P m ∪ J P → I.Hold m T → I.score m (P m) < I.score m T → ¬ I.Clean P m T
/-- a valid state in which no agent alone raises the total score -/
structure NoGain (P : State A G) : Prop where
  valid : I.Valid P
  own : I.NoOwn P

variable {I} {P : State A G}
/-- the new state if one agent alone changes its holding -/
theorem own_changes (hP : I.Valid P) (m : A) (T : Finset G) (hm : ¬ I.Frozen P m) (hT : T ⊆ P m ∪ J P) (hH : I.Hold m T)
    (hs : I.score m (P m) < I.score m T) : I.Changes P (Function.update P m T) := by
  have hfz : ∀ i g, P i = {g} → I.Wanted P g → i ≠ m := fun i g h1 h2 e => hm (e ▸ ⟨g, h1, h2⟩)
  have hd : ∀ j, j ≠ m → Disjoint T (P j) := fun j hj => disjoint_left.2 fun g hg hg' => by
    rcases mem_union.1 (hT hg) with h | h
    · exact hj (hP.toIsState.uniq hg' h)
    · exact (mem_J g).1 h j hg'
  refine ⟨⟨fun i => ?_, fun i j hij => ?_⟩, fun x hx => ?_, fun x hl hx => ?_, fun g hg => ?_, fun g hg hl => ?_⟩
  · by_cases h : i = m
    · subst h; simpa using hH
    · simpa [h] using hP.hold i
  · by_cases h : i = m
    · subst h; simpa [hij.symm] using hd j hij.symm
    · by_cases h' : j = m
      · subst h'; simpa [h] using (hd i h).symm
      · simpa [h, h'] using hP.disj i j hij
  · exfalso
    by_cases h : x = m
    · subst h; simp at hx; omega
    · simp [h] at hx
  · exfalso
    have h : x ≠ m := fun h => hm (h ▸ hP.leader_frozen x hl)
    rw [Function.update_of_ne h, hl.2.1] at hx
    exact I.ne_ab x (singleton_injective hx)
  · obtain ⟨i, hi⟩ := hP.v1 g hg
    exact ⟨i, by rw [Function.update_of_ne (hfz i g hi hg), hi]⟩
  · obtain ⟨i, hi, rfl⟩ := hl
    obtain ⟨z, h1, h2, h3⟩ := hP.v3 i hi
    exact ⟨z, h1, h2, by rw [Function.update_of_ne (hfz z _ h3 hg), h3]⟩
theorem own_valid (hP : I.Valid P) (m : A) (T : Finset G) (hm : ¬ I.Frozen P m) (hT : T ⊆ P m ∪ J P) (hH : I.Hold m T)
    (hs : I.score m (P m) < I.score m T) (hc : I.Clean P m T) :
    I.Valid (Function.update P m T) ∧ I.tot P < I.tot (Function.update P m T) := by
  refine ⟨(own_changes hP m T hm hT hH hs).valid hP fun i hi _ j T' hj hT' => ?_, ?_⟩
  · have h : i = m := by by_contra h; exact hi (Function.update_of_ne h _ _)
    subst h
    rw [Function.update_of_ne hj] at hT'
    rw [Function.update_self]; exact hc j T' hj hT'
  · refine sum_lt_sum (fun i _ => ?_) ⟨m, mem_univ _, by simpa using hs⟩
    by_cases h : i = m
    · subst h; simpa using hs.le
    · simp [h]
/-- Lemma 5.2(a) -/
theorem NoOwn.three (h : I.NoOwn P) (hP : I.Valid P) (m : A) (T : Finset G) (hm : ¬ I.Frozen P m) (hT : T ⊆ P m ∪ J P) (hH : I.Hold m T)
    (hs : I.score m (P m) < I.score m T) : 3 ≤ T.card ∧ ¬ I.Clean P m T := by
  have hc := h m T hm hT hH hs
  refine ⟨?_, hc⟩
  by_contra hlt
  exact hc fun j T' _ hT' => hP.pair_clean m hm T hT (by omega) j T' hT'
/-- a safe pair of goods that `q` has or that are leftover contradicts (a) -/
theorem NoOwn.no_pair (h : I.NoOwn P) (hP : I.Valid P) (q : A) (hq : I.Middle P q) (x y : G) (hx : x ∈ I.R q) (hx' : x ∈ J P)
    (hy : y ∈ P q) : ¬ I.Safe q {x, y} := fun hs => by
  have hR : ({x, y} : Finset G) ⊆ I.R q := I.sub2 q hx (hq.1 hy)
  have := (h.three hP q {x, y} (hP.two_goods q (.inr hq)).1 (by
    intro g hg; rcases mem_insert.1 hg with rfl | hg
    · exact mem_union_right _ hx'
    · rw [mem_singleton.1 hg]; exact mem_union_left _ hy) (.inr (.inr (.inr (.inr ⟨hR, hs⟩))))
    (by rw [I.score_safe q _ hR hs, I.score_mid q _ hq]; omega)).1
  have := card_le_two (a := x) (b := y); omega
/-- the other good of a pair -/
theorem Middle.other {q : A} (hq : I.Middle P q) (p : G) (_hp : p ∈ P q) : ∃ p' ∈ P q, p' ≠ p :=
  exists_mem_ne (by rw [hq.2.1]; omega) p
/-- Lemma 5.2(b) -/
theorem NoOwn.key (h : I.NoOwn P) (hP : I.Valid P) (q : A) (hq : I.Middle P q) : I.key P q ∉ J P := fun hJ => by
  have hk := (I.mid_key q _ hq).1
  obtain ⟨p, hp⟩ := card_pos.1 (by rw [hq.2.1]; omega : 0 < (P q).card)
  by_cases hs : I.Safe q {I.key P q, p}
  · exact h.no_pair hP q hq _ p (mem_sdiff.1 hk).1 hJ hp hs
  · obtain ⟨p', h1, h2⟩ := hq.other p hp
    exact h.no_pair hP q hq _ p' (mem_sdiff.1 hk).1 hJ h1 (I.mid_other q _ hq p p' hp h1 h2 hs _ hk)
theorem NoOwn.E_disj (h : I.NoOwn P) (hP : I.Valid P) (q : A) (hq : I.Middle P q) (p : G) (hp : p ∈ P q) (hs : ¬ I.Safe q {I.key P q, p}) :
    Disjoint (I.E P q) (J P) := by
  refine disjoint_left.2 fun g hg hJ => ?_
  obtain ⟨p', h1, h2⟩ := hq.other p hp
  exact h.no_pair hP q hq g p' (mem_sdiff.1 hg).1 hJ h1 (I.mid_other q _ hq p p' hp h1 h2 hs _ hg)

end Core
end EFX.K4
