import Lean4k.Run.RingsOk
/-! # Section 8: the preparation, the pile and the offers of the program -/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
open Core (J nF nL mem_J Ld Load pile nx mem_pile)
variable {n m : ℕ}
variable {D : Data n m} {I : Core (Fin n) (Fin m)} (r : Rep D I)
include r

/-! ### Preparation -/

theorem lowAt_val (P : St n m) (hP : I.IsState P.fn) (B : Finset (Fin m)) (i : Fin n) : (lowAt D P B i).val = true ↔ I.Low P.fn i ∧ B = {I.a i} := by
  simp only [lowAt, ↓val_bind_iff, ↓op_and, ↓dec_iff, Tab.get_val, r.a, isLow_val r P hP]
theorem pointer_ok (P : St n m) (hP : I.Valid P.fn) : I.Points P.fn (tab n (pointer D P)).val.fn := by
  intro y hy
  obtain ⟨g, hg, hw⟩ := id hy
  have e : (tab n (pointer D P)).val.fn y = ((findT (all n) (lowAt D P (P.fn y))).val).getD
      (((findT (all n) fun i => claims D P i (P.fn y)).val).getD y) := by rw [tab_val]; rfl
  rw [e]
  cases h1 : (findT (all n) (lowAt D P (P.fn y))).val with
  | some i =>
    have h2 := (lowAt_val r P hP.toIsState _ _).1 (findT_some h1).2
    rw [Option.getD_some]
    exact ⟨h2.2 ▸ I.low_claim i _ h2.1.1 (hP.hold i) h2.1.2, fun _ => h2⟩
  | none =>
    have h2 := findT_none.1 h1
    rw [Option.getD_none]
    cases h3 : (findT (all n) fun i => claims D P i (P.fn y)).val with
    | none =>
      obtain ⟨i, hi⟩ := hw
      exact absurd ((claims_val r P i _).2 (hg ▸ hi)) (findT_none.1 h3 i (List.mem_finRange i))
    | some j =>
      exact ⟨(claims_val r P j _).1 (findT_some h3).2, fun ⟨i, h4, h5⟩ => absurd ((lowAt_val r P hP.toIsState _ _).2 ⟨h4, h5⟩) (h2 i (List.mem_finRange i))⟩
theorem prepare_ok {P : St n m} {F : Fu n m} (hC : I.Calm P.fn F.fn) {μ : ℕ × ℕ × ℕ} {noF : Fu n m} (hn : noF.fn = fun _ => none) :
    CtxOk I (prepare D P F μ noF).val := by
  have hP := hC.1.1
  let t1 := (tab n (isFrozen D P)).val
  have h1 : ∀ i, t1.fn i = true ↔ I.Frozen P.fn i := fun i => by rw [tab_val]; exact isFrozen_val r P hP.toIsState i
  let t2 := (tab n (smallAt D P t1)).val
  have h2 : ∀ i, t2.fn i = true ↔ I.Small P.fn i := fun i => by
    rw [tab_val]
    simp only [smallAt, ↓val_bind_iff, ↓op_and, ↓and_iff, ↓not_iff, ↓dec_iff, ↓anyT_val, Tab.get_val, h1, subs_val r, claims_val r, Core.Small, and_assoc]
    exact and_congr Iff.rfl (and_congr ⟨fun ⟨T, _, h⟩ => ⟨T, h⟩, fun ⟨T, h⟩ => ⟨T, h.1.trans sdiff_subset, h⟩⟩ Iff.rfl)
  let t3 := (tab n fun i => do isMid D i (← P.get i)).val
  have h3 : ∀ i, t3.fn i = true ↔ I.Middle P.fn i := fun i => by
    rw [tab_val, val_bind_iff, Tab.get_val]; exact isMid_val r i _
  have h4 : ∀ i, (tab n (softAt D P t2)).val.fn i = true ↔ I.Soft P.fn i := fun i => by
    rw [tab_val]
    simp only [softAt, ↓val_bind_iff, ↓op_and, ↓and_iff, ↓dec_iff, Tab.get_val, h2, isMild_val r, r.b, Core.Soft, and_assoc]
  have h5 : ∀ i, (tab n (bigAt D P t3)).val.fn i = true ↔ I.Lazy P.fn i ∨ I.Middle P.fn i := fun i => by
    rw [tab_val]
    simp only [bigAt, ↓val_bind_iff, ↓op_or, Tab.get_val, h3, isLazy_val r]
  have h6 : ∀ i, (tab n (inWAt D P F t3)).val.fn i = true ↔ I.InW P.fn F.fn i := fun i => by
    rw [tab_val]
    simp only [inWAt, ↓val_bind_iff, ↓op_or, ↓and_iff, Tab.get_val, h3, isLeader_val r P hP.toIsState, Core.InW, Option.isNone_iff_eq_none]
  have h7 : ∀ i, (tab n (keyAt D P)).val.fn i = I.key P.fn i := fun i => by
    rw [tab_val]
    simp only [keyAt, Timed.bind_val, op_val, Tab.get_val, r.a, r.b, Core.key]; congr
  have h8 : ∀ g, (tab m (isLeft P)).val.fn g = true ↔ g ∈ J P.fn := fun g => by rw [tab_val]; exact isLeft_val P g
  exact { calm := hC, noF := hn, frozen := h1, soft := h4, small := h2, big := h5, mid := h3, s := pointer_ok r P hP, inW := h6, key := h7, left := h8 }

/-! ### The pile -/

variable {c : Ctx n m} (hc : CtxOk I c) {lo : Lo n m} {l : Ld (Fin n) (Fin m)} {H : Fin n → Finset (Fin m)}
omit r in
include hc in
theorem pileOf_val (hl : LoOk lo l H) (g : Fin m) : (pileOf c lo).val.fn g = true ↔ g ∈ pile c.P.fn H := by
  rw [pileOf, tab_val]
  simp only [↓val_bind_iff, ↓op_and, Tab.get_val, hc.left, mem_pile, Option.isNone_iff_eq_none]
  refine and_congr Iff.rfl ⟨fun h i hi => ?_, fun h => ?_⟩
  · rw [(hl.h g i).2 hi] at h; simp at h
  · cases e : lo.h.fn g with
    | none => rfl
    | some i => exact absurd ((hl.h g i).1 e) (h i)
omit r in
/-- the owner of `g`: the agent that holds or stores it, or `z` -/
theorem ownerOf_val (hl : LoOk lo l H) (P : St n m) (g : Fin m) (z : Fin n) :
    g ∈ P.fn (ownerOf P lo.h g z).val ∪ H (ownerOf P lo.h g z).val ∨ (g ∈ pile P.fn H ∧ (ownerOf P lo.h g z).val = z) := by
  simp only [ownerOf, Timed.bind_val, op_val, Tab.get_val]
  cases h1 : (findT (all n) fun i => do op 1 (decide (g ∈ (← P.get i)))).val with
  | some i =>
    have h2 := (findT_some h1).2
    simp only [↓val_bind_iff, ↓op_dec, Tab.get_val] at h2
    exact .inl (mem_union_left _ h2)
  | none =>
    have h2 := findT_none.1 h1
    simp only [ne_eq, ↓val_bind_iff, ↓op_dec, Tab.get_val] at h2
    simp only [Option.getD_none]
    cases h3 : lo.h.fn g with
    | some i => exact .inl (mem_union_right _ ((hl.h g i).1 h3))
    | none => exact .inr ⟨(mem_pile g).2 ⟨(mem_J g).2 fun i => h2 i (List.mem_finRange i), fun i hi => by rw [(hl.h g i).2 hi] at h3; simp at h3⟩, rfl⟩
omit r in
theorem ownerOf_hold {P : St n m} (hP : I.IsState P.fn) (h : Tab m (Option (Fin n))) {g : Fin m} {i z : Fin n} (hg : g ∈ P.fn i) :
    (ownerOf P h g z).val = i := by
  simp only [ownerOf, Timed.bind_val, op_val, Tab.get_val]
  cases h1 : (findT (all n) fun i => do op 1 (decide (g ∈ (← P.get i)))).val with
  | some j =>
    have h2 := (findT_some h1).2
    simp only [↓val_bind_iff, ↓op_dec, Tab.get_val] at h2
    exact hP.uniq h2 hg
  | none =>
    refine absurd ?_ (findT_none.1 h1 i (List.mem_finRange i))
    simp only [↓val_bind_iff, ↓op_dec, Tab.get_val]; exact hg

/-! ### Offers -/

theorem inside_val {q : Fin m → Timed Bool} {k : ℕ} {x : Fin n} {T S : Finset (Fin m)} (hq : ∀ g, (q g).val = true ↔ g ∈ S) (hk : k = S.card)
    (hT : T ⊆ I.R x) : (inside D q k x T).val = true ↔ T ⊂ S := by
  unfold inside
  rw [val_bind_iff, names_val r]
  simp only [↓val_bind_iff, ↓op_and, ↓op_or, ↓not_iff, ↓dec_iff, ↓allT_val, hq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ssubset_of_subset_of_ne (fun g hg => ?_) fun e => by rw [e] at h2; omega
    have := hT hg
    exact (h1 g (by simpa [Core.R] using this)).resolve_left (not_not.2 hg)
  · intro h
    refine ⟨fun g _ => ?_, hk ▸ card_lt_card h⟩
    by_cases hg : g ∈ T
    exacts [.inr (h.1 hg), .inl hg]
/-- `least` gives a claim with the fewest goods -/
theorem least_ok (i : Fin n) (q : Fin n → Finset (Fin m) → Timed Bool) :
    (∀ p, (least D c i q).val = some p → (p.1 ≠ i ∧ I.Claim p.1 (c.P.fn p.1) p.2 ∧ (q p.1 p.2).val = true) ∧
      ∀ p' : Fin n × Finset (Fin m), p'.1 ≠ i ∧ I.Claim p'.1 (c.P.fn p'.1) p'.2 ∧ (q p'.1 p'.2).val = true → p.2.card ≤ p'.2.card) ∧
    ((least D c i q).val = none → ∀ p' : Fin n × Finset (Fin m), ¬ (p'.1 ≠ i ∧ I.Claim p'.1 (c.P.fn p'.1) p'.2 ∧ (q p'.1 p'.2).val = true)) := by
  let C : Fin n × Finset (Fin m) → Prop := fun p => p.1 ≠ i ∧ I.Claim p.1 (c.P.fn p.1) p.2 ∧ (q p.1 p.2).val = true
  -- `s` is best among the candidates in `Q`
  let Best : (Fin n × Finset (Fin m) → Prop) → Option (Fin n × Finset (Fin m)) → Prop := fun Q s =>
    (∀ p, s = some p → C p ∧ ∀ p', Q p' → C p' → p.2.card ≤ p'.2.card) ∧ (s = none → ∀ p', Q p' → ¬ C p')
  have inner : ∀ (x : Fin n) (L : List (Finset (Fin m))) (Q : Fin n × Finset (Fin m) → Prop) s, Best Q s →
      Best (fun p => Q p ∨ (p.1 = x ∧ p.2 ∈ L)) (loopT L s fun s T => do
        let y ← claims D c.P x T
        let z ← q x T
        op 8 (if x ≠ i ∧ y = true ∧ z = true ∧ (∀ p ∈ s, T.card < p.2.card) then some (x, T) else s)).val := by
    intro x L
    induction L with
    | nil => intro Q s h; exact (by simpa using h : Best (fun p => Q p ∨ (p.1 = x ∧ p.2 ∈ ([] : List (Finset (Fin m))))) s)
    | cons T L ih =>
      intro Q s h
      rw [loopT_cons]
      have hstep : Best (fun p => Q p ∨ p = (x, T)) ((do
          let y ← claims D c.P x T
          let z ← q x T
          op 8 (if x ≠ i ∧ y = true ∧ z = true ∧ (∀ p ∈ s, T.card < p.2.card) then some (x, T) else s) : Timed _)).val := by
        simp only [Timed.bind_val, op_val]
        split_ifs with h'
        · obtain ⟨h1, h2, h3, h4⟩ := h'
          rw [claims_val r] at h2
          refine ⟨fun p hp => ?_, fun hp => by simp at hp⟩
          obtain rfl := Option.some.inj hp
          refine ⟨⟨h1, h2, h3⟩, fun p' hp' hC => ?_⟩
          rcases hp' with hp' | rfl
          · cases hs : s with
            | none => exact absurd hC (h.2 hs p' hp')
            | some p => exact (h4 p (by rw [hs]; rfl)).le.trans ((h.1 p hs).2 p' hp' hC)
          · exact le_rfl
        · refine ⟨fun p hp => ⟨(h.1 p hp).1, fun p' hp' hC => ?_⟩, fun hp p' hp' hC => ?_⟩
          · rcases hp' with hp' | rfl
            · exact (h.1 p hp).2 p' hp' hC
            · by_contra hlt
              exact h' ⟨hC.1, (claims_val r _ _ _).2 hC.2.1, hC.2.2, fun p'' hp'' => by
                rw [hp] at hp''; obtain rfl := Option.some.inj hp''; exact not_le.1 hlt⟩
          · rcases hp' with hp' | rfl
            · exact h.2 hp p' hp' hC
            · exact h' ⟨hC.1, (claims_val r _ _ _).2 hC.2.1, hC.2.2, fun p'' hp'' => by rw [hp] at hp''; simp at hp''⟩
      have := ih _ _ hstep
      have e : (fun p : Fin n × Finset (Fin m) => (Q p ∨ p = (x, T)) ∨ (p.1 = x ∧ p.2 ∈ L)) = fun p => Q p ∨ (p.1 = x ∧ p.2 ∈ T :: L) := by
        funext p; obtain ⟨a, b⟩ := p
        simp only [Prod.mk.injEq, List.mem_cons, eq_iff_iff]; tauto
      rwa [e] at this
  have := loopT_inv (fun k s => Best (fun p => (p.1 : ℕ) < k ∧ p.2 ∈ (subs D p.1).val) s) none (fun s x => do
      loopT (← subs D x) s fun s T => do
        let y ← claims D c.P x T
        let z ← q x T
        op 8 (if x ≠ i ∧ y = true ∧ z = true ∧ (∀ p ∈ s, T.card < p.2.card) then some (x, T) else s))
    ⟨fun p hp => by simp at hp, fun _ p' hp' => absurd hp'.1 (by omega)⟩ (fun x s hs => by
      have := inner x (subs D x).val _ s hs
      have e : (fun p : Fin n × Finset (Fin m) => ((p.1 : ℕ) < x ∧ p.2 ∈ (subs D p.1).val) ∨ (p.1 = x ∧ p.2 ∈ (subs D x).val)) =
          fun p => (p.1 : ℕ) < x + 1 ∧ p.2 ∈ (subs D p.1).val := by
        funext p; obtain ⟨a, b⟩ := p
        simp only [eq_iff_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
          exacts [⟨by omega, h2⟩, ⟨by omega, h2⟩]
        · rintro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
          · exact .inl ⟨h, h2⟩
          · obtain rfl := Fin.ext h; exact .inr ⟨rfl, h2⟩
      rw [e] at this; exact this)
  have hin : ∀ p', C p' → ((p'.1 : ℕ) < n ∧ p'.2 ∈ (subs D p'.1).val) := fun p' h => ⟨p'.1.2, (subs_val r _ _).2 (h.2.1.1.trans sdiff_subset)⟩
  exact ⟨fun p hp => ⟨(this.1 p hp).1, fun p' h => (this.1 p hp).2 p' (hin p' h) h⟩, fun hp p' h => this.2 hp p' (hin p' h) h⟩

end EFX.K4.Run
