import Lean4k.Run.OffersOk
/-! # Section 8: the program loads the full agents and the small agents -/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
open Core (J nF nL mem_J Ld Load pile nx mem_pile)
variable {n m : ℕ}
variable {D : Data n m} {I : Core (Fin n) (Fin m)} (r : Rep D I)
variable {c : Ctx n m} (hc : CtxOk I c) {lo : Lo n m} {l : Ld (Fin n) (Fin m)} {H : Fin n → Finset (Fin m)}

/-- the number of goods for which a table is true -/
theorem count_val {q : Fin m → Timed Bool} {S : Finset (Fin m)} (hq : ∀ g, (q g).val = true ↔ g ∈ S) :
    (sumT (all m) fun g => do
      let z ← q g
      op 1 (if z then 1 else 0)).val = S.card := by
  rw [sumT_fin]
  have : ∀ g, (do
      let z ← q g
      op 1 (if z then 1 else 0) : Timed ℕ).val = if g ∈ S then 1 else 0 := fun g => if_congr (hq g) rfl rfl
  simp only [this]
  rw [← card_filter]; congr 1; ext g; simp
include hc in
theorem full_ok : LoOk (fullLoad c).val (Core.fullLd c.F.fn) (Core.fullSt c.P.fn c.F.fn) := by
  have hT : ∀ i, (tab n fun i => do op 2 (((← c.F.get i).map Prod.snd).getD ∅)).val.fn i = (Core.fullLd c.F.fn).T i := fun i => by rw [tab_val]; rfl
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, fun g i => ?_⟩
  · change (tab n _).val.fn i = true ↔ _
    rw [tab_val]; simp [Core.fullLd]
  · change (tab n _).val.fn i = true ↔ _
    rw [tab_val]; simp [Core.fullLd]
  · change (tab n _).val.fn = _
    funext i; rw [tab_val]; rfl
  · funext i; exact hT i
  · change (tab m _).val.fn g = _ ↔ _
    rw [tab_val]
    simp only [Timed.bind_val, op_val]
    have hS := hc.calm.1.2
    have hmem : ∀ i, g ∈ Core.fullSt c.P.fn c.F.fn i ↔ g ∈ (Core.fullLd c.F.fn).T i ∧ g ∈ J c.P.fn := fun i => by
      unfold Core.fullSt
      split_ifs with h
      · exact mem_inter
      · refine ⟨fun h' => absurd h' (notMem_empty g), fun h' => absurd h'.1 ?_⟩
        have : c.F.fn i = none := by simpa [Core.fullLd] using h
        simp [Core.fullLd, this]
    rw [hmem]
    have hu : ∀ i j, g ∈ (Core.fullLd c.F.fn).T i → g ∈ (Core.fullLd c.F.fn).T j → i = j := fun i j h1 h2 => by
      by_contra hij
      simp only [Core.fullLd] at h1 h2
      cases e : c.F.fn i with
      | none => rw [e] at h1; simp at h1
      | some p => cases e' : c.F.fn j with
        | none => rw [e'] at h2; simp at h2
        | some p' => rw [e] at h1; rw [e'] at h2; exact disjoint_left.1 (hS.disj i j _ _ _ _ hij e e') h1 h2
    split_ifs with hJ
    · change c.left.fn g = true at hJ
      constructor
      · intro h
        have := (findT_some h).2
        simp only [↓val_bind_iff, ↓op_dec, Tab.get_val] at this
        rw [← hT]; exact ⟨this, (hc.left g).1 hJ⟩
      · rintro ⟨h1, -⟩
        cases hf : (findT (all n) fun i => do op 1 (decide (g ∈ (← (tab n fun i => do op 2 (((← c.F.get i).map Prod.snd).getD ∅)).val.get i)))).val with
        | none =>
          refine absurd ?_ (findT_none.1 hf i (List.mem_finRange i))
          simp only [↓val_bind_iff, ↓op_dec, Tab.get_val]
          rw [hT]; exact h1
        | some j =>
          have := (findT_some hf).2
          simp only [↓val_bind_iff, ↓op_dec, Tab.get_val] at this
          rw [hT] at this
          rw [hu i j h1 this]
    · exact ⟨fun h => by simp at h, fun h => absurd ((hc.left g).2 h.2) (by exact hJ)⟩

/-! ### One small agent -/

/-- an output of the program: a state with a larger measure, or an allocation that finishes `P` -/
def OutOk (I : Core (Fin n) (Fin m)) (P : St n m) (F : Fu n m) : Out n m → Prop
  | .inl C => Better I P F C
  | .inr X => I.IsFinish P.fn X.fn
/-- the loading while the small agents are loaded -/
structure SmallInv (I : Core (Fin n) (Fin m)) (c : Ctx n m) (lo : Lo n m) (l : Ld (Fin n) (Fin m)) (H : Fin n → Finset (Fin m)) : Prop where
  ok : LoOk lo l H
  load : I.Loaded c.P.fn c.F.fn c.s.fn l H
  rel : l.R = ∅
  full : ∀ m, (c.F.fn m).isSome → m ∈ l.L
  kind : ∀ m ∈ l.L, (c.F.fn m).isSome ∨ I.Small c.P.fn m
  tried : I.Tried c.P.fn c.F.fn c.s.fn l fun _ _ => False

include r hc
theorem restOf_ok (h : SmallInv I c lo l H) (y : Fin n) (hy : I.Small c.P.fn y) :
    ∃ q, I.Rest c.P.fn l H y q (restOf D c lo y).val.fn := by
  have hP := hc.calm.1.1
  have hl := h.ok
  let Z := (pileOf c lo).val
  have hZ : ∀ g, Z.fn g = true ↔ g ∈ pile c.P.fn H := pileOf_val hc hl
  have hk := count_val (q := fun g => Z.get g) hZ
  let k := (sumT (all m) fun g => do
    let z ← Z.get g
    op 1 (if z then 1 else 0)).val
  let q : Fin n → Fin m := fun j => if Z.fn (I.c j) = true then I.c j else I.d j
  let t : Tab n Bool := (tab n fun j => do
    let c' ← D.c.get j
    let d ← D.d.get j
    let so ← c.soft.get j
    let lo ← lo.L.get j
    let z ← Z.get c'
    let w ← Z.get d
    op 14 (decide (j ≠ y ∧ so = true ∧ ¬ lo = true ∧ (c' ∈ c.P.fn y ∨ z = true) ∧ (d ∈ c.P.fn y ∨ w = true) ∧ 2 < (c.P.fn y).card + k))).val
  have ht : ∀ j, t.fn j = true ↔ I.Takes c.P.fn l H y j := fun j => by
    rw [tab_val]
    simp only [↓val_bind_iff, ↓op_dec, Tab.get_val, r.c, r.d, hc.soft, hl.L, hZ, Core.Takes]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    have hd : Disjoint (c.P.fn y) (pile c.P.fn H) := disjoint_left.2 fun g h1 h2 => (mem_J g).1 ((mem_pile g).1 h2).1 y h1
    have hK : (I.K j).card = 2 := by rw [Core.K, card_pair (ne r j).2.2.2.2.2]
    have hkk : k = (pile c.P.fn H).card := hk
    rw [hkk, ← card_union_of_disjoint hd, ← mem_union, ← mem_union]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ssubset_of_subset_of_ne (fun g hg => ?_) fun e => by rw [← e, hK] at h3; omega
      rcases mem_insert.1 hg with rfl | hg
      exacts [h1, mem_singleton.1 hg ▸ h2]
    · intro h
      exact ⟨h.1 (by simp [Core.K]), h.1 (by simp [Core.K]), hK ▸ card_lt_card h⟩
  let q' : Tab n (Fin m) := (tab n fun j => do
    let c' ← D.c.get j
    let d ← D.d.get j
    let z ← Z.get c'
    op 1 (if z then c' else d)).val
  have hq : ∀ j, q'.fn j = q j := fun j => by rw [tab_val]; simp only [Timed.bind_val, op_val, Tab.get_val, r.c, r.d]; rfl
  let f : Fin m → Option (Fin n) := fun g => (findT (all n) fun j => do
      let u ← t.get j
      let w ← q'.get j
      op 2 (u && decide (w = g))).val
  have hX : ∀ g, (restOf D c lo y).val.fn g = (ownerOf c.P lo.h g ((f g).getD y)).val := fun g => by
    change (tab m _).val.fn g = _
    rw [tab_val]; rfl
  refine ⟨q, fun j hj => ?_, fun g => ?_⟩
  · obtain ⟨g, hg, hg'⟩ := Core.takes_good hy.2.2 hj
    by_cases h1 : Z.fn (I.c j) = true
    · simp only [q, if_pos h1]; exact ⟨by simp [Core.K], (hZ _).1 h1⟩
    · simp only [q, if_neg h1]
      refine ⟨by simp [Core.K], ?_⟩
      rcases mem_insert.1 hg with rfl | hg
      · exact absurd ((hZ _).2 hg') h1
      · rwa [← mem_singleton.1 hg]
  · rw [hX]
    rcases ownerOf_val hl c.P g ((f g).getD y) with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · refine .inr ?_
      rw [h2]
      cases e : f g with
      | some j =>
        have := (findT_some e).2
        simp only [↓val_bind_iff, ↓op_and, ↓dec_iff, Tab.get_val, ht, hq] at this
        exact .inl ⟨h1, this⟩
      | none =>
        refine .inr ⟨h1, rfl, fun j hj hqj => absurd ?_ (findT_none.1 e j (List.mem_finRange j))⟩
        simp only [↓val_bind_iff, ↓op_and, ↓dec_iff, Tab.get_val, ht, hq]
        exact ⟨hj, hqj⟩
theorem offerSmall_ok (X : Tab m (Fin n)) (y : Fin n) :
    (∀ p, (offerSmall D c X y).val = some p → I.SmallCand c.P.fn y (univ.filter fun g => X.fn g = y) p ∧
      ∀ p', I.SmallCand c.P.fn y (univ.filter fun g => X.fn g = y) p' → p.2.card ≤ p'.2.card) ∧
    ((offerSmall D c X y).val = none → ∀ p', ¬ I.SmallCand c.P.fn y (univ.filter fun g => X.fn g = y) p') := by
  let B := univ.filter fun g => X.fn g = y
  let q : Fin n → Finset (Fin m) → Timed Bool := fun x T => do
    let i ← inside D (fun g => do
      let o ← X.get g
      op 1 (decide (o = y))) (sumT (all m) fun g => do
        let o ← X.get g
        op 1 (if o = y then 1 else 0)).val x T
    op 10 (i && decide (c.soft.fn y = true → X.fn (I.c y) = y ∧ X.fn (I.d y) = y → T ⊂ {I.b y, I.c y, I.d y}))
  have e : (offerSmall D c X y).val = (least D c y q).val := by
    unfold offerSmall
    rw [Timed.bind_val, Timed.bind_val, names_val r]; rfl
  have hk : (sumT (all m) fun g => do
        let o ← X.get g
        op 1 (if o = y then 1 else 0)).val = B.card := by
    rw [sumT_fin, card_filter]; rfl
  have hq : ∀ x T, T ⊆ I.R x → ((q x T).val = true ↔ T ⊂ B ∧ (I.Soft c.P.fn y → I.K y ⊆ B → T ⊂ I.T3 y)) := fun x T hT => by
    simp only [q, ↓val_bind_iff, ↓op_and, ↓dec_iff]
    refine and_congr (inside_val r (S := B) (fun g => ?_) hk hT) ?_
    · simp only [↓val_bind_iff, ↓op_dec, Tab.get_val]; simp [B]
    · rw [hc.soft]
      have : I.K y ⊆ B ↔ X.fn (I.c y) = y ∧ X.fn (I.d y) = y := by simp [Core.K, B, insert_subset_iff]
      rw [this]; rfl
  have hC : ∀ p : Fin n × Finset (Fin m), I.SmallCand c.P.fn y B p ↔ p.1 ≠ y ∧ I.Claim p.1 (c.P.fn p.1) p.2 ∧ (q p.1 p.2).val = true := fun p => by
    unfold Core.SmallCand
    refine and_congr Iff.rfl (and_congr_right fun h => ?_)
    rw [hq _ _ (h.1.trans sdiff_subset)]
  have := least_ok r (c := c) y q
  rw [e]
  exact ⟨fun p hp => ⟨(hC p).2 (this.1 p hp).1, fun p' h => (this.1 p hp).2 p' ((hC p').1 h)⟩, fun hp p' h => this.2 hp p' ((hC p').1 h)⟩
variable (hμ : c.μ = (measure D c.P c.F).val)
include hμ
/-- after one round of the loop over the small agents -/
theorem loadSmall_ok (h : SmallInv I c lo l H) (y : Fin n) :
    match (loadSmall D c (.inr lo) y).val with
    | .inl o => OutOk I c.P c.F o
    | .inr lo' => ∃ l' H', SmallInv I c lo' l' H' ∧ l.L ⊆ l'.L ∧ (I.Small c.P.fn y → y ∈ l'.L) := by
  have hN := hc.calm.noGain
  have hl := h.ok
  simp only [loadSmall, Timed.bind_val]
  split_ifs with h1
  · change (!c.small.fn y || lo.L.fn y) = true at h1
    refine ⟨l, H, h, subset_rfl, fun h2 => (hl.L y).1 ?_⟩
    rw [Bool.or_eq_true, not_iff] at h1
    exact h1.resolve_left (not_not.2 ((hc.small y).2 h2))
  change ¬ (!c.small.fn y || lo.L.fn y) = true at h1
  rw [Bool.or_eq_true, not_iff, hc.small, hl.L] at h1
  push Not at h1
  obtain ⟨hy, hyl⟩ := h1
  obtain ⟨q, hq⟩ := restOf_ok r hc h y hy
  simp only [Timed.bind_val]
  generalize (restOf D c lo y).val = X at hq ⊢
  classical
  rw [finish_val r c.P X]
  by_cases hf : I.IsFinish c.P.fn X.fn
  · rw [if_pos hf]; exact hf
  rw [if_neg hf]
  obtain ⟨k1, k2, k3, k4⟩ := h.load.small_rest hN.valid y hy hyl hq hf
  have hoff := offerSmall_ok r hc X y
  simp only [Timed.bind_val]
  cases ho : (offerSmall D c X y).val with
  | none =>
    obtain ⟨p, hp⟩ := Core.small_cand hN y hy k1 (k2.trans (union_subset_union_right fun g hg => ((mem_pile g).1 hg).1)) k4
    exact absurd hp (hoff.2 ho p)
  | some p =>
    obtain ⟨x, T⟩ := p
    obtain ⟨hT, hmin⟩ := hoff.1 _ ho
    have h4 := h.load.small_offer hN h.tried hc.s y hy hyl k2 k3 hT hmin
    have hstore := h.load.store
    have hok : LoOk (storeTo c (addTo lo y x T).val y T).val (l.small y x T) (Function.update H y (T ∩ J c.P.fn)) := by
      refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, fun g i => ?_⟩
      · change (lo.L.set y true).val.fn i = true ↔ i ∈ insert y l.L
        rw [Tab.set_val, mem_insert]
        by_cases hi : i = y
        · subst hi; simp
        · rw [Function.update_of_ne hi, hl.L]; simp [hi]
      · change lo.R.fn i = true ↔ i ∈ (∅ : Finset (Fin n))
        rw [hl.R, h.rel]
      · change (lo.x.set y x).val.fn = Function.update l.x y x
        rw [Tab.set_val, hl.x]
      · change (lo.T.set y T).val.fn = Function.update l.T y T
        rw [Tab.set_val, hl.T]
      · change (tab m _).val.fn g = some i ↔ _
        rw [tab_val]
        have e : ((do
            let o ← lo.h.get g
            let f ← c.left.get g
            op 3 (if f && decide (g ∈ T) then some y else o) : Timed _)).val = if g ∈ J c.P.fn ∧ g ∈ T then some y else lo.h.fn g := by
          simp only [Timed.bind_val, op_val, Tab.get_val]
          exact if_congr (by rw [and_iff, dec_iff, hc.left]) rfl rfl
        refine (iff_of_eq (congrArg (· = some i) e)).trans ?_
        have hHy : H y = ∅ := hstore.only y hyl
        split_ifs with hg
        · constructor
          · intro h'; obtain rfl := Option.some.inj h'
            rw [Function.update_self]; exact mem_inter.2 ⟨hg.2, hg.1⟩
          · intro h'
            by_cases hi : i = y
            · rw [hi]
            · rw [Function.update_of_ne hi] at h'
              have : g ∈ pile c.P.fn H := (mem_union.1 (h4.2.2.1 hg.2)).resolve_left fun h5 => (mem_J g).1 hg.1 y h5
              exact absurd h' (((mem_pile g).1 this).2 i)
        · rw [hl.h]
          by_cases hi : i = y
          · subst hi
            rw [Function.update_self, hHy]
            exact ⟨fun h' => absurd h' (notMem_empty g), fun h' => absurd ⟨(mem_inter.1 h').2, (mem_inter.1 h').1⟩ hg⟩
          · rw [Function.update_of_ne hi]
    simp only [Timed.bind_val]
    cases ht : (tryRings D c (storeTo c (addTo lo y x T).val y T).val none).val with
    | some C => exact tryRings_some r hc hμ ht
    | none =>
      have hTr := (tryRings_none r hc hμ hok ht).mono (X' := fun _ _ => False) fun _ _ h => h.elim
      exact ⟨_, _, ⟨hok, h.load.small_add hN hc.calm.1.2 hc.s h.rel h.kind y hy hyl x T h4 hTr, rfl, fun i hi => mem_insert_of_mem (h.full i hi),
        fun i hi => (mem_insert.1 hi).elim (fun e => .inr (e ▸ hy)) (h.kind i), hTr⟩, subset_insert _ _, fun _ => mem_insert_self _ _⟩

end EFX.K4.Run
