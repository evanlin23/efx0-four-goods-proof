import Lean4k.Run.Search
import Lean4k.Run.TestsOk
/-! # Section 8: the program tries all trades that Sections 6 and 7 use -/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
open Core (J nF nL mem_J Ld Load pile nx mem_pile)
variable {n m : ℕ}

/-- an invariant of a loop over all agents or all goods -/
theorem loopT_inv {β : Type} {k : ℕ} (Q : ℕ → β → Prop) (s : β) (f : β → Fin k → Timed β) (h0 : Q 0 s)
    (hs : ∀ (i : Fin k) s, Q i s → Q (i + 1) (f s i).val) : Q k (loopT (all k) s f).val := by
  have key : ∀ (l : List (Fin k)) (t : ℕ) (s : β), (∀ j (h : j < l.length), (l[j] : ℕ) = t + j) → Q t s → Q (t + l.length) (loopT l s f).val := by
    intro l
    induction l with
    | nil => intro t s _ h; exact h
    | cons a l ih =>
      intro t s hl h
      rw [loopT_cons, List.length_cons, Nat.add_comm l.length, ← Nat.add_assoc]
      have ha : (a : ℕ) = t := (hl 0 (Nat.succ_pos _)).trans (Nat.add_zero t)
      refine ih (t + 1) _ (fun j hj => ?_) (by have := hs a s (ha ▸ h); rwa [ha] at this)
      have := hl (j + 1) (by simpa using hj)
      rw [List.getElem_cons_succ] at this; omega
  have := key (all k) 0 s (fun j h => by simp [all]) h0
  simpa [all] using this
theorem find_first {k : ℕ} {p : Fin k → Bool} {i : Fin k} (h : (all k).find? p = some i) : p i = true ∧ ∀ j, j < i → p j ≠ true := by
  refine ⟨by simpa using List.find?_some h, fun j hj hp => ?_⟩
  obtain ⟨-, as, bs, h2, h3⟩ := List.find?_eq_some_iff_append.1 h
  have hs : (all k).Pairwise (· < ·) := List.pairwise_lt_finRange k
  have hm : j ∈ all k := List.mem_finRange j
  rw [h2] at hs hm
  rcases List.mem_append.1 hm with h4 | h4
  · simpa [hp] using h3 j h4
  · rcases List.mem_cons.1 h4 with h4 | h4
    · omega
    · have := (List.pairwise_cons.1 (List.pairwise_append.1 hs).2.1).1 j h4; omega

/-- what the program knows about the state `(P, F)` -/
structure CtxOk (I : Core (Fin n) (Fin m)) (c : Ctx n m) : Prop where
  calm : I.Calm c.P.fn c.F.fn
  noF : c.noF.fn = fun _ => none
  frozen : ∀ i, c.frozen.fn i = true ↔ I.Frozen c.P.fn i
  soft : ∀ i, c.soft.fn i = true ↔ I.Soft c.P.fn i
  small : ∀ i, c.small.fn i = true ↔ I.Small c.P.fn i
  big : ∀ i, c.big.fn i = true ↔ I.Lazy c.P.fn i ∨ I.Middle c.P.fn i
  mid : ∀ i, c.mid.fn i = true ↔ I.Middle c.P.fn i
  s : I.Points c.P.fn c.s.fn
  inW : ∀ i, c.inW.fn i = true ↔ I.InW c.P.fn c.F.fn i
  key : ∀ i, c.key.fn i = I.key c.P.fn i
  left : ∀ g, c.left.fn g = true ↔ g ∈ J c.P.fn
/-- the tables of a loading -/
structure LoOk (lo : Lo n m) (l : Ld (Fin n) (Fin m)) (H : Fin n → Finset (Fin m)) : Prop where
  L : ∀ i, lo.L.fn i = true ↔ i ∈ l.L
  R : ∀ i, lo.R.fn i = true ↔ i ∈ l.R
  x : lo.x.fn = l.x
  T : lo.T.fn = l.T
  h : ∀ g i, lo.h.fn g = some i ↔ g ∈ H i

variable {D : Data n m} {I : Core (Fin n) (Fin m)} (r : Rep D I) {c : Ctx n m} (hc : CtxOk I c) {lo : Lo n m} {l : Ld (Fin n) (Fin m)}
  {H : Fin n → Finset (Fin m)}
section
variable (hl : LoOk lo l H)
include hl
theorem next_val (y : Fin n) : (next c lo y).val = nx c.s.fn l y := by
  simp only [next, Timed.bind_val, op_val, Tab.get_val, hl.x, nx]
  exact if_congr (hl.L y) rfl rfl
include hc in
theorem giftOf_val (y : Fin n) : (giftOf c lo y).val = I.gift c.P.fn l y := by
  simp only [giftOf, Timed.bind_val, op_val, Tab.get_val, hl.x, hl.T, hc.key, Core.gift]
  exact if_congr (hl.R y) rfl (if_congr (hl.L y) rfl rfl)
theorem walk_val (y : Fin n) (i : Fin n) : (walk c lo y).val.fn i = (nx c.s.fn l)^[i] y := by
  let W₀ := (tab n fun _ => (pure y : Timed (Fin n))).val
  let f : Tab n (Fin n) × Fin n → Fin n → Timed (Tab n (Fin n) × Fin n) := fun p i => do
      let W ← p.1.set i p.2
      let z ← next c lo p.2
      return (W, z)
  have := loopT_inv (fun k (p : Tab n (Fin n) × Fin n) => p.2 = (nx c.s.fn l)^[k] y ∧ ∀ j : Fin n, (j : ℕ) < k → p.1.fn j = (nx c.s.fn l)^[j] y)
    (W₀, y) f ⟨rfl, fun j hj => absurd hj (by omega)⟩ (fun i p h => by
      refine ⟨?_, fun j hj => ?_⟩
      · change (next c lo p.2).val = _
        rw [next_val hl, h.1, Function.iterate_succ_apply']
      · change (p.1.set i p.2).val.fn j = _
        rw [Tab.set_val]
        by_cases hji : j = i
        · subst hji; rw [Function.update_self, h.1]
        · rw [Function.update_of_ne hji]; exact h.2 j (by have : (j : ℕ) ≠ i := fun e => hji (Fin.ext e); omega))
  exact this.2 i i.2
end
include r hc
theorem holding_val (x : Fin n) (S H : Finset (Fin m)) : (holding D c x S H).val = I.newHold c.P.fn x S H := by
  classical
  simp only [holding, Timed.bind_val, op_val, Tab.get_val, names_val r, hc.key, Core.newHold, Core.pick]
  refine if_congr (and_congr ?_ (hc.mid x)) rfl rfl
  rw [← Bool.not_eq_true, claims_val r]
open Classical in
theorem ring_val (hl : LoOk lo l H) {y : Fin n} {k : Fin n} {S₀ : Finset (Fin m)} {σ : Equiv.Perm (Fin n)} {P' : State (Fin n) (Fin m)}
    (hA : I.Along c.P.fn c.s.fn l y k S₀ σ P') (e : Bool) :
    (ring D c lo (walk c lo y).val S₀ k e).val.fn = if e = true then I.whole c.P.fn P' σ else P' := by
  funext x
  have hW := walk_val (c := c) hl y
  simp only [ring, tab_val, Timed.bind_val, Tab.get_val]
  have hrest : σ x = x → P' x = c.P.fn x := hA.trade.rest x
  cases hf : (findT (all n) fun i => do op 3 (decide (i ≤ k ∧ (← (walk c lo y).val.get i) = x))).val with
  | none =>
    have hx : σ x = x := by
      by_contra hx
      obtain ⟨i, hi, e⟩ := (hA.mem x).1 hx
      have hin : i < n := by have := k.2; omega
      refine findT_none.1 hf ⟨i, hin⟩ (List.mem_finRange _) ?_
      simp only [↓val_bind_iff, ↓op_dec, Tab.get_val, hW]
      exact ⟨hi, e.symm⟩
    change c.P.fn x = _
    split_ifs
    · rw [Core.whole, if_neg fun h => h.1 hx, hrest hx]
    · rw [hrest hx]
  | some i =>
    have hi := (findT_some hf).2
    simp only [↓val_bind_iff, ↓op_dec, Tab.get_val, hW] at hi
    obtain ⟨hik, hix⟩ := hi
    have hik' : (i : ℕ) ≤ k := hik
    have hx : σ x ≠ x := (hA.mem x).2 ⟨i, hik', hix.symm⟩
    simp only [Timed.bind_val, op_val, Tab.get_val, rel_val r, hW, giftOf_val hc hl, holding_val r hc]
    have hP' : P' x = I.newHold c.P.fn x (if (i : ℕ) = 0 then S₀ else I.gift c.P.fn l ((nx c.s.fn l)^[(i : ℕ) - 1] y))
        (if i = k then S₀ else I.gift c.P.fn l x) := by
      conv_lhs => rw [hA.new]
      rw [Core.newState, if_neg hx]
      congr 1
      · by_cases h0 : (i : ℕ) = 0
        · rw [if_pos h0]
          have : σ.symm x = (nx c.s.fn l)^[(k : ℕ)] y := by
            rw [Equiv.symm_apply_eq, hA.back, ← hix, h0]; rfl
          rw [this, Function.update_self]
        · rw [if_neg h0]
          have : σ.symm x = (nx c.s.fn l)^[(i : ℕ) - 1] y := by
            rw [Equiv.symm_apply_eq, hA.step _ (by omega), ← hix]; congr 1; omega
          rw [this, Function.update_of_ne]
          intro e; have := hA.inj _ _ (by omega) le_rfl e; omega
      · by_cases h0 : i = k
        · rw [if_pos h0, ← hix, h0, Function.update_self]
        · rw [if_neg h0, Function.update_of_ne]
          intro e; rw [← hix] at e
          exact h0 (Fin.ext (hA.inj _ _ hik' le_rfl e))
    rw [← hP']
    by_cases he : e = true
    · rw [if_pos he]
      have hm := hc.mid x
      unfold Core.whole
      by_cases hq : I.Middle c.P.fn x
      · rw [if_pos ⟨he, hm.2 hq⟩, if_pos ⟨hx, hq⟩]; rfl
      · rw [if_neg fun h => hq (hm.1 h.2), if_neg fun h => hq h.2]
    · rw [if_neg he, if_neg fun h => he h.1]

/-- a result of the program that is larger than `(P, F)` -/
def Better (I : Core (Fin n) (Fin m)) (P : St n m) (F : Fu n m) (C : St n m × Fu n m) : Prop :=
  I.Good (C.1.fn, C.2.fn) ∧ I.MeasLt (P.fn, F.fn) (C.1.fn, C.2.fn)
omit hc in
theorem check_better {P : St n m} {F : Fu n m} (hP : I.IsState P.fn) {μ : ℕ × ℕ × ℕ} (hμ : μ = (measure D P F).val) {P' : St n m} {F' : Fu n m}
    {C : St n m × Fu n m} (h : (check D μ P' F').val = some C) : Better I P F C := by
  obtain ⟨rfl, h1, h2⟩ := check_some r P hP hμ h; exact ⟨h1, h2⟩
variable (hμ : c.μ = (measure D c.P c.F).val)
include hμ
theorem tryRings_some {o : Option (Fin n × Finset (Fin m))} {C : St n m × Fu n m} (h : (tryRings D c lo o).val = some C) : Better I c.P c.F C := by
  obtain ⟨y, -, h⟩ := tryT_some h
  simp only [Timed.bind_val] at h
  obtain ⟨k, -, h⟩ := tryT_some h
  obtain ⟨S₀, -, h⟩ := tryT_some h
  simp only [Timed.bind_val] at h
  have hP := hc.calm.1.1.toIsState
  rcases orT_some h with h | h
  · exact check_better r hP hμ h
  rcases orT_some h with h | h
  · exact check_better r hP hμ h
  rcases orT_some h with h | h <;> exact check_better r hP hμ h
theorem tryRings_none (hl : LoOk lo l H) {o : Option (Fin n × Finset (Fin m))} (h : (tryRings D c lo o).val = none) :
    I.Tried c.P.fn c.F.fn c.s.fn l fun x T => o = some (x, T) := by
  have hN := hc.calm.noGain
  have hP := hN.valid.toIsState
  -- what the program tried for one trade
  have key : ∀ {y k S₀ σ P'}, I.Along c.P.fn c.s.fn l y k S₀ σ P' →
      (I.Good (P', fun _ => none) → ¬ I.MeasLt (c.P.fn, c.F.fn) (P', fun _ => none)) ∧
      (I.Good (I.whole c.P.fn P' σ, fun _ => none) → ¬ I.MeasLt (c.P.fn, c.F.fn) (I.whole c.P.fn P' σ, fun _ => none)) ∧
      (I.Good (P', c.F.fn) → ¬ I.MeasLt (c.P.fn, c.F.fn) (P', c.F.fn)) ∧
      (I.Good (P', Function.update c.F.fn y o) → ¬ I.MeasLt (c.P.fn, c.F.fn) (P', Function.update c.F.fn y o)) := by
    intro y k S₀ σ P' hA
    have hk : k < n := by
      have := card_le_card_of_injOn (s := range (k + 1)) (t := univ) (fun i => (nx c.s.fn l)^[i] y) (fun _ _ => mem_univ _) fun i hi j hj e =>
        hA.inj i j (by simp at hi; omega) (by simp at hj; omega) e
      simp at this; omega
    have hS : S₀ ⊆ I.R y := by
      have hz : σ ((nx c.s.fn l)^[k] y) ≠ (nx c.s.fn l)^[k] y := (hA.mem _).2 ⟨k, le_rfl, rfl⟩
      have := hA.trade.recv _ hz
      rw [Function.update_self, hA.back] at this
      rcases this with h1 | h1 | h1
      · exact h1.1.1.trans sdiff_subset
      · rw [h1.2.1, singleton_subset_iff]
        unfold Core.key; split_ifs
        exacts [by simp [Core.R], by simp [Core.R]]
      · rcases h1.2.1 with e | e <;> rw [e] <;> intro g <;> simp only [Core.K, Core.R, mem_insert, mem_singleton] <;> tauto
    have h1 := tryT_none h y (List.mem_finRange y)
    simp only [Timed.bind_val] at h1
    have h2 := tryT_none (tryT_none h1 ⟨k, hk⟩ (List.mem_finRange _)) S₀ ((subs_val r y S₀).2 hS)
    simp only [Timed.bind_val] at h2
    obtain ⟨h3, h4⟩ := orT_none h2
    obtain ⟨h4, h5⟩ := orT_none h4
    obtain ⟨h5, h6⟩ := orT_none h5
    have e1 := ring_val r hc hl (k := ⟨k, hk⟩) hA false
    have e2 := ring_val r hc hl (k := ⟨k, hk⟩) hA true
    simp only [Bool.false_eq_true, if_false, if_true] at e1 e2
    have k1 := check_none r c.P hP hμ h3
    have k2 := check_none r c.P hP hμ h4
    have k3 := check_none r c.P hP hμ h5
    have k4 := check_none r c.P hP hμ h6
    rw [e1, hc.noF] at k1
    rw [e2, hc.noF] at k2
    rw [e1] at k3
    rw [e1, Tab.set_val] at k4
    exact ⟨k1, k2, k3, k4⟩
  have hle : ∀ {y k S₀ σ P'}, I.Along c.P.fn c.s.fn l y k S₀ σ P' → I.tot P' ≤ I.tot c.P.fn := fun hA => by
    by_contra hlt
    exact (key hA).1 ⟨hA.trade.valid hN.valid hN.own, Core.fullSys_none _⟩ (.inl (not_le.1 hlt))
  have heq : ∀ {y k S₀ σ P'}, I.Along c.P.fn c.s.fn l y k S₀ σ P' → I.tot c.P.fn = I.tot P' := fun hA => (hA.trade.score hN (hle hA)).symm
  refine ⟨fun hA => ⟨hle hA, ?_⟩, fun hA hF => ?_, fun hA x T ho hf hF => ?_⟩
  · by_contra hlt
    obtain ⟨S', h'⟩ := hA.trade.whole hN (hle hA)
    exact (key hA).2.1 ⟨h'.valid hN.valid hN.own, Core.fullSys_none _⟩ (.inl (not_le.1 hlt))
  · by_contra hlt
    exact (key hA).2.2.1 ⟨hA.trade.valid hN.valid hN.own, hF⟩ (.inr ⟨heq hA, .inr ⟨rfl, not_le.1 hlt⟩⟩)
  · subst ho
    exact (key hA).2.2.2 ⟨hA.trade.valid hN.valid hN.own, hF⟩ (.inr ⟨heq hA, .inl (Core.nF_update _ _ _ hf)⟩)

end EFX.K4.Run
