import Lean4k.Run.SmallOk
import Lean4k.Remaining.Finish
/-! # Section 8: the program loads the lazy agents and the middle agents -/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
open Core (J nF nL mem_J Ld Load pile nx mem_pile)
variable {n m : ℕ}
variable {D : Data n m} {I : Core (Fin n) (Fin m)} (r : Rep D I)
variable {c : Ctx n m} (hc : CtxOk I c) {lo : Lo n m} {l : Ld (Fin n) (Fin m)} {H : Fin n → Finset (Fin m)}

/-- the goods for which a table is true -/
def goods (U : Tab m Bool) : Finset (Fin m) := univ.filter fun g => U.fn g = true
theorem mem_goods (U : Tab m Bool) (g : Fin m) : g ∈ goods U ↔ U.fn g = true := by simp [goods]

/-- what is known after `v` has looked at the first `k` goods -/
def Taken (I : Core (Fin n) (Fin m)) (P : St n m) (S : Finset (Fin m)) (v : Fin n) (k : ℕ) (r : Tab m Bool × ℕ × Option (Fin m)) : Prop :=
  r.2.1 = (goods r.1).card ∧ goods r.1 ⊆ S ∧ match r.2.2 with
    | none => (∀ g, g ∈ goods r.1 ↔ g ∈ S ∧ (g : ℕ) < k) ∧ I.Clean P.fn v (P.fn v ∪ goods r.1)
    | some g => g ∈ goods r.1 ∧ I.Clean P.fn v (P.fn v ∪ (goods r.1).erase g) ∧ ¬ I.Clean P.fn v (P.fn v ∪ goods r.1)
include r
theorem inside_union {P : St n m} {v : Fin n} {U : Tab m Bool} (hd : Disjoint (P.fn v) (goods U)) {k : ℕ} (hk : k = (goods U).card) (x : Fin n) (T : Finset (Fin m))
    (hT : T ⊆ I.R x) : (inside D (fun g => do
        let u ← U.get g
        op 2 (decide (g ∈ P.fn v) || u)) ((P.fn v).card + k) x T).val = true ↔ T ⊂ P.fn v ∪ goods U := by
  refine inside_val r (fun g => ?_) (by rw [card_union_of_disjoint hd, hk]) hT
  simp only [↓val_bind_iff, ↓op_or, ↓dec_iff, Tab.get_val, mem_union, mem_goods]
theorem takeGoods_ok (hP : I.Valid c.P.fn) {Z : Tab m Bool} {S : Finset (Fin m)} (hZ : ∀ g, Z.fn g = true ↔ g ∈ S) (hS : S ⊆ J c.P.fn) (v : Fin n) :
    Taken I c.P S v m (takeGoods D c Z v).val := by
  classical
  have hdis : ∀ U : Tab m Bool, goods U ⊆ S → Disjoint (c.P.fn v) (goods U) := fun U hU =>
    disjoint_left.2 fun g h1 h2 => (mem_J g).1 (hS (hU h2)) v h1
  unfold takeGoods
  rw [Timed.bind_val, Timed.bind_val, Tab.get_val]
  refine loopT_inv (fun k s => Taken I c.P S v k s) _ _ ?_ ?_
  · have h0 : goods (tab m fun _ => (pure false : Timed Bool)).val = ∅ := by
      ext g; rw [mem_goods, tab_val]; simp
    unfold Taken
    simp only [h0]
    exact ⟨rfl, empty_subset _, fun g => by simp, by rw [union_empty]; exact hP.v2 v⟩
  · rintro g ⟨U, k, e⟩ h
    unfold Taken at h ⊢
    obtain ⟨h1, h2, h3⟩ := h
    dsimp only at h1 h2 h3
    cases e with
    | some g' => exact ⟨h1, h2, h3⟩
    | none =>
      dsimp only at h3
      rw [Timed.bind_val]
      by_cases hz : Z.fn g = true
      · have hb : ((none : Option (Fin m)).isSome || !(Z.get g).val) = false := by rw [Tab.get_val, hz]; rfl
        rw [Timed.bind_val, op_val]
        simp only [hb, Bool.false_eq_true, if_false]
        have hgS := (hZ g).1 hz
        have hgU : g ∉ goods U := fun h => absurd ((h3.1 g).1 h).2 (lt_irrefl _)
        have hU' : goods (U.set g true).val = insert g (goods U) := by
          ext x; rw [mem_goods, Tab.set_val, mem_insert, mem_goods]
          by_cases hx : x = g
          · subst hx; simp
          · rw [Function.update_of_ne hx]; simp [hx]
        have hsub : goods (U.set g true).val ⊆ S := by rw [hU']; exact insert_subset hgS h2
        have hcard : k + 1 = (goods (U.set g true).val).card := by rw [hU', card_insert_of_notMem hgU, h1]
        have hb : (anyClaim D c.P v fun x T => inside D (fun g' => do
            let u ← (U.set g true).val.get g'
            op 2 (decide (g' ∈ c.P.fn v) || u)) ((c.P.fn v).card + (k + 1)) x T).val = true ↔
            ¬ I.Clean c.P.fn v (c.P.fn v ∪ goods (U.set g true).val) := by
          rw [anyClaim_val r]
          unfold Core.Clean
          push Not
          refine exists_congr fun x => exists_congr fun T => and_congr_right fun _ => and_congr_right fun h' => ?_
          exact inside_union r (hdis _ hsub) hcard x T (h'.1.trans sdiff_subset)
        simp only [Timed.bind_val, op_val, Timed.pure_val]
        by_cases hq : I.Clean c.P.fn v (c.P.fn v ∪ goods (U.set g true).val)
        · have := mt hb.1 (not_not.2 hq)
          refine ⟨hcard, hsub, ?_⟩
          simp only [if_neg this]
          refine ⟨fun x => ?_, hq⟩
          rw [hU', mem_insert, h3.1]
          constructor
          · rintro (rfl | ⟨h, h'⟩)
            exacts [⟨hgS, by omega⟩, ⟨h, by omega⟩]
          · rintro ⟨h, h'⟩
            by_cases hx : x = g
            · exact .inl hx
            · exact .inr ⟨h, by have : (x : ℕ) ≠ g := fun e => hx (Fin.ext e); omega⟩
        · refine ⟨hcard, hsub, ?_⟩
          simp only [if_pos (hb.2 hq)]
          refine ⟨by rw [hU']; exact mem_insert_self _ _, ?_, hq⟩
          rw [hU', erase_insert hgU]; exact h3.2
      · have hb : ((none : Option (Fin m)).isSome || !(Z.get g).val) = true := by
          rw [Tab.get_val, Bool.not_eq_true _ |>.mp hz]; rfl
        rw [Timed.bind_val, op_val]
        simp only [hb, if_true, Timed.pure_val]
        refine ⟨h1, h2, fun x => ?_, h3.2⟩
        rw [h3.1]
        refine and_congr_right fun h => ⟨fun h' => by omega, fun h' => ?_⟩
        have : (x : ℕ) ≠ g := fun e => hz ((hZ g).2 (Fin.ext e ▸ h))
        omega
omit r in
include hc in
/-- Steps 3 and 4 -/
theorem release_ok {v m' w v' : Fin n} {k : ℕ} (hl : LoOk lo l H) (hvL : v ∈ l.L) (hHv : H v = ∅) (hac : I.Acyc c.P.fn c.s.fn l) (hb : I.Before c.P.fn c.F.fn c.s.fn l v m' w k)
    (hr : I.Reach c.P.fn c.s.fn l v v') (hv' : ¬ I.Act c.P.fn l v') {U : Tab m Bool} (hU : goods U ⊆ pile c.P.fn H) {g : Fin m} (hg : g ∈ goods U) :
    ∃ lo', (release c lo v U g).val = some (lo', v') ∧ LoOk lo' (l.release m') (Core.give H v m' (goods U) g) := by
  have hW := walk_val (c := c) hl v
  have bound : ∀ t, (∀ i, i < t → I.Act c.P.fn l ((nx c.s.fn l)^[i] v)) → t < n := fun t ht => by
    have := card_le_card_of_injOn (s := range (t + 1)) (t := univ) (fun i => (nx c.s.fn l)^[i] v) (fun _ _ => mem_univ _) fun i hi j hj e =>
      (hac v).inj t ht i j (by simp at hi; omega) (by simp at hj; omega) e
    simp at this; omega
  -- the first agent of `W` after `v`
  have hi : (findT (all n) fun i => do
      let y ← (walk c lo v).val.get i
      let w ← c.inW.get y
      op 2 (decide (i.1 ≠ 0) && w)).val = some ⟨k + 1, bound (k + 1) fun i hi => hb.act i (by omega)⟩ := by
    have hp : ∀ i : Fin n, (do
      let y ← (walk c lo v).val.get i
      let w ← c.inW.get y
      op 2 (decide (i.1 ≠ 0) && w) : Timed Bool).val = true ↔ (i : ℕ) ≠ 0 ∧ I.InW c.P.fn c.F.fn ((nx c.s.fn l)^[i] v) := fun i => by
      simp only [↓val_bind_iff, ↓op_and, ↓dec_iff, Tab.get_val, hc.inW, hW]
    rw [findT_val]
    have hlt := bound (k + 1) fun i hi => hb.act i (by omega : i ≤ k)
    have hk1 : (do
      let y ← (walk c lo v).val.get ⟨k + 1, hlt⟩
      let w ← c.inW.get y
      op 2 (decide ((⟨k + 1, hlt⟩ : Fin n).1 ≠ 0) && w) : Timed Bool).val = true := (hp ⟨k + 1, hlt⟩).2 ⟨by simp, by rw [show ((nx c.s.fn l)^[((⟨k + 1, hlt⟩ : Fin n) : ℕ)] v) = w from hb.eq_w]; exact hb.inW⟩
    cases e : (all n).find? (fun i => (do
      let y ← (walk c lo v).val.get i
      let w ← c.inW.get y
      op 2 (decide (i.1 ≠ 0) && w) : Timed Bool).val) with
    | none => exact absurd hk1 (List.find?_eq_none.1 e _ (List.mem_finRange _))
    | some i =>
      obtain ⟨h1, h2⟩ := find_first e
      obtain ⟨h3, h4⟩ := (hp i).1 h1
      congr 1
      refine Fin.ext ?_
      rcases lt_trichotomy (i : ℕ) (k + 1) with h | h | h
      · exact absurd h4 (hb.first i (by omega) (by omega))
      · exact h
      · exact absurd hk1 (h2 ⟨k + 1, hlt⟩ h)
  obtain ⟨t, ht, htv⟩ := hr
  have htn := bound t ht
  -- the end of the walk
  have hj : (findT (all n) fun i => do
      let y ← (walk c lo v).val.get i
      let lo' ← lo.L.get y
      let f ← c.frozen.get y
      op 2 !(lo' || f)).val = some ⟨t, htn⟩ := by
    have hp : ∀ i : Fin n, (do
      let y ← (walk c lo v).val.get i
      let lo' ← lo.L.get y
      let f ← c.frozen.get y
      op 2 !(lo' || f) : Timed Bool).val = true ↔ ¬ I.Act c.P.fn l ((nx c.s.fn l)^[i] v) := fun i => by
      simp only [↓val_bind_iff, ↓op_not, Bool.or_eq_true, Tab.get_val, hc.frozen, hl.L, hW, Core.Act]
    rw [findT_val]
    have hk1 := (hp ⟨t, htn⟩).2 (by rw [show ((nx c.s.fn l)^[((⟨t, htn⟩ : Fin n) : ℕ)] v) = v' from htv]; exact hv')
    cases e : (all n).find? (fun i => (do
      let y ← (walk c lo v).val.get i
      let lo' ← lo.L.get y
      let f ← c.frozen.get y
      op 2 !(lo' || f) : Timed Bool).val) with
    | none => exact absurd hk1 (List.find?_eq_none.1 e _ (List.mem_finRange _))
    | some i =>
      obtain ⟨h1, h2⟩ := find_first e
      congr 1
      refine Fin.ext ?_
      rcases lt_trichotomy (i : ℕ) t with h | h | h
      · exact absurd (ht i h) ((hp i).1 h1)
      · exact h
      · exact absurd hk1 (h2 ⟨t, htn⟩ h)
  have hy : (walk c lo v).val.fn ⟨k + 1 - 1, by have := bound (k + 1) fun i hi => hb.act i (by omega); omega⟩ = m' := by rw [hW]; exact hb.eq_m
  have hvv : (walk c lo v).val.fn ⟨t, htn⟩ = v' := by rw [hW]; exact htv
  unfold release
  rw [Timed.bind_val, Timed.bind_val, Timed.bind_val, hi, hj]
  simp only [Timed.bind_val, Tab.get_val, hvv, Timed.pure_val, op_val]
  refine ⟨_, rfl, fun i => hl.L i, fun i => ?_, hl.x, hl.T, fun g' i => ?_⟩
  · change (lo.R.set ((walk c lo v).val.fn ⟨k + 1 - 1, _⟩) true).val.fn i = true ↔ i ∈ insert m' l.R
    rw [hy, Tab.set_val, mem_insert]
    by_cases hi : i = m'
    · subst hi; simp
    · rw [Function.update_of_ne hi, hl.R]; simp [hi]
  · change (tab m _).val.fn g' = some i ↔ _
    rw [tab_val]
    simp only [Timed.bind_val, op_val]
    change (if g' = g then (if (walk c lo v).val.fn ⟨k + 1 - 1, _⟩ = v then none else some ((walk c lo v).val.fn ⟨k + 1 - 1, _⟩)) else
      if U.fn g' = true then some v else if lo.h.fn g' = some ((walk c lo v).val.fn ⟨k + 1 - 1, _⟩) then none else lo.h.fn g') = some i ↔ _
    rw [hy]
    unfold Core.give
    have hUg := fun h : g' ∈ goods U => (mem_pile g').1 (hU h)
    by_cases h1 : g' = g
    · subst h1
      rw [if_pos rfl]
      by_cases hiv : i = v
      · subst hiv
        rw [Function.update_self]
        split_ifs with h
        · simp
        · simp [h]
      · rw [Function.update_of_ne hiv]
        by_cases him : i = m'
        · subst him; rw [if_neg hiv, Function.update_self]; simp
        · rw [Function.update_of_ne him]
          refine ⟨fun h => ?_, fun h => absurd h ((hUg hg).2 i)⟩
          split_ifs at h
          exact absurd (Option.some.inj h).symm him
    · rw [if_neg h1]
      by_cases h2 : U.fn g' = true
      · rw [if_pos h2]
        have h2' := (mem_goods U g').2 h2
        by_cases hiv : i = v
        · subst hiv; rw [Function.update_self]; simp [h1, h2']
        · rw [Function.update_of_ne hiv]
          refine ⟨fun h => absurd (Option.some.inj h).symm hiv, fun h => ?_⟩
          by_cases him : i = m'
          · subst him; rw [Function.update_self, mem_singleton] at h; exact absurd h h1
          · rw [Function.update_of_ne him] at h; exact absurd h ((hUg h2').2 i)
      · rw [if_neg h2]
        have h2' := mt (mem_goods U g').1 h2
        by_cases hiv : i = v
        · subst hiv
          rw [Function.update_self]
          refine ⟨fun h => ?_, fun h => absurd (mem_erase.1 h).2 h2'⟩
          split_ifs at h
          rw [hl.h, hHv] at h; exact absurd h (notMem_empty _)
        · rw [Function.update_of_ne hiv]
          by_cases him : i = m'
          · subst him
            rw [Function.update_self, mem_singleton]
            refine ⟨fun h => ?_, fun h => absurd h h1⟩
            split_ifs at h with h3
            exact absurd h h3
          · rw [Function.update_of_ne him, ← hl.h]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · split_ifs at h; exact h
            · rw [if_neg]
              · exact h
              · rw [h]; exact fun e => him (Option.some.inj e)

/-- the loading before a lazy or middle agent `v` is loaded -/
structure BigInv (I : Core (Fin n) (Fin m)) (c : Ctx n m) (lo : Lo n m) (l : Ld (Fin n) (Fin m)) (H : Fin n → Finset (Fin m)) (v : Fin n) : Prop where
  ok : LoOk lo l H
  ready : I.Ready c.P.fn c.F.fn c.s.fn l H
  new : v ∉ l.L
  kind : I.Lazy c.P.fn v ∨ I.Middle c.P.fn v
  reach : ∀ y ∈ l.R, I.Reach c.P.fn c.s.fn l y v
theorem addTo_ok (hl : LoOk lo l H) (v x : Fin n) (T : Finset (Fin m)) : LoOk (addTo lo v x T).val (l.add v x T) H := by
  refine ⟨fun i => ?_, hl.R, ?_, ?_, hl.h⟩
  · change (lo.L.set v true).val.fn i = true ↔ i ∈ insert v l.L
    rw [Tab.set_val, mem_insert]
    by_cases hi : i = v
    · subst hi; simp
    · rw [Function.update_of_ne hi, hl.L]; simp [hi]
  · change (lo.x.set v x).val.fn = Function.update l.x v x
    rw [Tab.set_val, hl.x]
  · change (lo.T.set v T).val.fn = Function.update l.T v T
    rw [Tab.set_val, hl.T]
variable (hμ : c.μ = (measure D c.P c.F).val)
include hc hμ
/-- after one round of the loop over the lazy agents and the middle agents -/
theorem loadBig_ok {v : Fin n} (h : BigInv I c lo l H v) (t : Fin n) :
    match (loadBig D c (.inr (lo, v)) t).val with
    | .inl o => OutOk I c.P c.F o
    | .inr p => ∃ l' H', BigInv I c p.1 l' H' p.2 ∧ l'.L = insert v l.L := by
  classical
  have hN := hc.calm.noGain
  have hP := hN.valid
  have hl := h.ok
  have hZ := pileOf_val hc hl
  have hJ : pile c.P.fn H ⊆ J c.P.fn := fun g hg => ((mem_pile g).1 hg).1
  have ht := takeGoods_ok r hP hZ hJ v
  simp only [loadBig, Timed.bind_val]
  generalize (takeGoods D c (pileOf c lo).val v).val = q at ht ⊢
  obtain ⟨U, k, e⟩ := q
  obtain ⟨h1, h2, h3⟩ := ht
  dsimp only at h1 h2 h3 ⊢
  cases e with
  | none =>
    dsimp only at h3 ⊢
    have hUp : goods U = pile c.P.fn H := by ext g; rw [h3.1]; exact and_iff_left g.2
    rw [hUp] at h3
    have hX : Core.TakesPile c.P.fn H v (tab m fun g => ownerOf c.P lo.h g v).val.fn := fun g => by
      rw [tab_val]; exact ownerOf_val hl c.P g v
    have := h.ready.take_pile hP v h.new h3.2 hX
    simp only [Timed.bind_val]
    rw [finish_val r c.P, if_pos this]
    exact this
  | some g =>
    dsimp only at h3 ⊢
    obtain ⟨hg, hcl, hncl⟩ := h3
    have hd : Disjoint (c.P.fn v) (goods U) := disjoint_left.2 fun g h4 h5 => (mem_J g).1 (hJ (h2 h5)) v h4
    have hl1 := least_ok r (c := c) v fun x T => inside D (fun g => do
      let u ← U.get g
      op 2 (decide (g ∈ c.P.fn v) || u)) ((c.P.fn v).card + k) x T
    have hC : ∀ p : Fin n × Finset (Fin m), (p.1 ≠ v ∧ I.Claim p.1 (c.P.fn p.1) p.2 ∧ (inside D (fun g => do
      let u ← U.get g
      op 2 (decide (g ∈ c.P.fn v) || u)) ((c.P.fn v).card + k) p.1 p.2).val = true) ↔
        p.1 ≠ v ∧ I.Claim p.1 (c.P.fn p.1) p.2 ∧ p.2 ⊂ c.P.fn v ∪ goods U := fun p =>
      and_congr_right fun _ => and_congr_right fun h' => inside_union r hd h1 p.1 p.2 (h'.1.trans sdiff_subset)
    have hoe : (offerBig D c U k v).val = (least D c v fun x T => inside D (fun g => do
      let u ← U.get g
      op 2 (decide (g ∈ c.P.fn v) || u)) ((c.P.fn v).card + k) x T).val := rfl
    rw [Timed.bind_val]
    cases ho : (offerBig D c U k v).val with
    | none =>
      exfalso
      rw [hoe] at ho
      refine hncl fun x T hx hT hlt => hl1.2 ho (x, T) ((hC _).2 ⟨hx, hT, hlt⟩)
    | some p =>
      obtain ⟨x, T⟩ := p
      rw [hoe] at ho
      obtain ⟨hT, hmin⟩ := hl1.1 _ ho
      rw [hC] at hT
      have hmin' : ∀ p : Fin n × Finset (Fin m), p.1 ≠ v ∧ I.Claim p.1 (c.P.fn p.1) p.2 ∧ p.2 ⊂ c.P.fn v ∪ goods U → T.card ≤ p.2.card :=
        fun p hp => hmin p ((hC p).2 hp)
      dsimp only
      rw [Timed.bind_val, Timed.bind_val]
      cases hor : (orT (check D c.μ c.P (c.F.set v (some (x, T))).val) (tryRings D c lo (some (x, T)))).val with
      | some C =>
        rcases orT_some hor with h' | h'
        · exact check_better r hP.toIsState hμ h'
        · exact tryRings_some r hc hμ h'
      | none =>
        obtain ⟨h4, h5⟩ := orT_none hor
        have hTr := tryRings_none r hc hμ hl h5
        have h4 := check_none r c.P hP.toIsState hμ h4
        rw [Tab.set_val] at h4
        have hoff := h.ready.offer hc.calm hTr hc.s v h.new h.kind h2 hg hcl hT hmin' fun hm hF hfs =>
          h4 ⟨hP, hfs⟩ (.inr ⟨rfl, .inl (Core.nF_update _ _ _ hF)⟩)
        obtain ⟨m', w, k', v', hb, hr', hrd, hv1, hv2, hv3⟩ := h.ready.step hc.calm hTr hc.s v h.new h.kind h.reach x (goods U) g T hoff rfl
        have hna : ¬ I.Act c.P.fn (l.add v x T) v' := fun h' => h'.elim hv1 (hP.two_goods v' hv2).1
        obtain ⟨lo', h6, h7⟩ := release_ok hc (addTo_ok r hl v x T) (mem_insert_self v l.L) (h.ready.store.only v h.new) hrd.acyc hb hr' hna h2 hg
        dsimp only
        rw [Timed.bind_val, Timed.bind_val, h6]
        exact ⟨_, _, ⟨h7, hrd, hv1, hv2, hv3⟩, rfl⟩

/-! ### One improvement -/

theorem phases_ok (z : Fin n) : ∃ o, (phases D c z).val = some o ∧ OutOk I c.P c.F o := by
  classical
  have hN := hc.calm.noGain
  have hP := hN.valid
  have h0 := full_ok hc
  unfold phases
  rw [Timed.bind_val, Timed.bind_val]
  cases h1 : (tryRings D c (fullLoad c).val none).val with
  | some C => exact ⟨_, rfl, tryRings_some r hc hμ h1⟩
  | none =>
  have hTr := (tryRings_none r hc hμ h0 h1).mono (X' := fun _ _ => False) fun _ _ h => h.elim
  obtain ⟨k1, k2, k3⟩ := Core.full_load hc.calm hTr hc.s
  have hinv : SmallInv I c (fullLoad c).val _ _ := ⟨h0, k1, k2, fun m => (k3 m).2, fun m hm => .inl ((k3 m).1 hm), hTr⟩
  have hloop := loopT_inv (fun k (s : Out n m ⊕ Lo n m) => match s with
      | .inl o => OutOk I c.P c.F o
      | .inr lo => ∃ l H, SmallInv I c lo l H ∧ ∀ y : Fin n, (y : ℕ) < k → I.Small c.P.fn y → y ∈ l.L)
    (.inr (fullLoad c).val) (loadSmall D c) ⟨_, _, hinv, fun y hy => absurd hy (by omega)⟩ (by
      intro y s hs
      cases s with
      | inl o => exact hs
      | inr lo =>
        obtain ⟨l, H, h2, h3⟩ := hs
        have := loadSmall_ok r hc hμ h2 y
        cases e : (loadSmall D c (.inr lo) y).val with
        | inl o => rw [e] at this; exact this
        | inr lo' =>
          rw [e] at this
          obtain ⟨l', H', h4, h5, h6⟩ := this
          refine ⟨l', H', h4, fun y' hy' hs => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hy' with h | h
          · exact h5 (h3 y' h hs)
          · obtain rfl := Fin.ext h; exact h6 hs)
  dsimp only
  rw [Timed.bind_val]
  cases h2 : (loopT (all n) (.inr (fullLoad c).val) (loadSmall D c)).val with
  | inl o => rw [h2] at hloop; exact ⟨o, rfl, hloop⟩
  | inr lo =>
  rw [h2] at hloop
  obtain ⟨l, H, h3, h4⟩ := hloop
  have hrd : I.Ready c.P.fn c.F.fn c.s.fn l H := ⟨h3.load, fun y hy => h4 y y.2 hy⟩
  have hfind : ∀ v : Fin n, (do
      let b ← c.big.get v
      let lo ← lo.L.get v
      op 2 (b && !lo) : Timed Bool).val = true ↔ (I.Lazy c.P.fn v ∨ I.Middle c.P.fn v) ∧ v ∉ l.L := fun v => by
    simp only [↓val_bind_iff, ↓op_and, ↓not_iff, Tab.get_val, hc.big, h3.ok.L]
  dsimp only
  rw [Timed.bind_val]
  cases h5 : (findT (all n) fun v => do
      let b ← c.big.get v
      let lo ← lo.L.get v
      op 2 (b && !lo)).val with
  | none =>
    have hall := hrd.all_loaded hc.calm hc.s (fun v hv => by
      by_contra h'; exact findT_none.1 h5 v (List.mem_finRange v) ((hfind v).2 ⟨hv, h'⟩))
      (tab m fun g => ownerOf c.P (tab m fun _ => (pure none : Timed (Option (Fin n)))).val g z).val.fn fun i g hg => by
        rw [tab_val]; exact ownerOf_hold hP.toIsState _ hg
    dsimp only
    rw [Timed.bind_val, Timed.bind_val, Timed.bind_val, finish_val r c.P, if_pos hall]
    exact ⟨_, rfl, hall⟩
  | some v =>
    obtain ⟨h6, h7⟩ := (hfind v).1 (findT_some h5).2
    have hloop := loopT_inv (fun k (s : Out n m ⊕ (Lo n m × Fin n)) => match s with
        | .inl o => OutOk I c.P c.F o
        | .inr p => ∃ l H, BigInv I c p.1 l H p.2 ∧ k ≤ l.L.card)
      (.inr (lo, v)) (loadBig D c) ⟨l, H, ⟨h3.ok, hrd, h7, h6, fun y hy => by rw [h3.rel] at hy; simp at hy⟩, Nat.zero_le _⟩ (by
        intro t s hs
        cases s with
        | inl o => exact hs
        | inr p =>
          obtain ⟨lo, v⟩ := p
          obtain ⟨l, H, h8, h9⟩ := hs
          have := loadBig_ok r hc hμ h8 t
          cases e : (loadBig D c (.inr (lo, v)) t).val with
          | inl o => rw [e] at this; exact this
          | inr p' =>
            rw [e] at this
            obtain ⟨l', H', h10, h11⟩ := this
            exact ⟨l', H', h10, by rw [h11, card_insert_of_notMem h8.new]; omega⟩)
    dsimp only
    rw [Timed.bind_val]
    cases h8 : (loopT (all n) (.inr (lo, v)) (loadBig D c)).val with
    | inl o => rw [h8] at hloop; exact ⟨o, rfl, hloop⟩
    | inr p =>
      rw [h8] at hloop
      obtain ⟨l', H', h9, h10⟩ := hloop
      have := card_lt_univ_of_notMem h9.new
      rw [Fintype.card_fin] at this; omega
omit hc hμ in
/-- **the program finds an improvement or an allocation that finishes the state** -/
theorem improve_ok (z : Fin n) {P : St n m} {F : Fu n m} (hG : I.Good (P.fn, F.fn)) : ∃ o, (improve D z P F).val = some o ∧ OutOk I P F o := by
  have hP := hG.1.toIsState
  have hn : (tab n fun _ => (pure none : Timed (Option (Fin n × Finset (Fin m))))).val.fn = fun _ => none := by funext i; rw [tab_val]; rfl
  unfold improve
  rw [Timed.bind_val, Timed.bind_val, Timed.bind_val]
  cases h1 : (tryAlone D P (measure D P F).val (tab n fun _ => (pure none : Timed (Option (Fin n × Finset (Fin m))))).val).val with
  | some C =>
    refine ⟨_, rfl, ?_⟩
    obtain ⟨i, -, h2⟩ := tryT_some h1
    rw [Timed.bind_val] at h2
    obtain ⟨T, -, h3⟩ := tryT_some h2
    exact check_better r hP rfl h3
  | none =>
    have hO : I.NoOwn P.fn := by
      intro i T h2 h3 h4 h5 h6
      have h7 := tryT_none h1 i (List.mem_finRange i)
      rw [Timed.bind_val] at h7
      have h8 := tryT_none h7 T ((subs_val r i T).2 h4.sub)
      rw [Timed.bind_val] at h8
      have h9 := check_none r P hP rfl h8
      rw [Tab.set_val, hn] at h9
      have := Core.own_valid hG.1 i T h2 h3 h4 h5 h6
      exact h9 ⟨this.1, Core.fullSys_none _⟩ (.inl this.2)
    have hc := prepare_ok r (μ := (measure D P F).val) ⟨hG, hO⟩ hn
    dsimp only
    rw [Timed.bind_val]
    exact phases_ok r hc rfl z
omit hc hμ in
/-- fewer than `(6n+1)(n+1)n` improvements lead to an allocation -/
theorem rounds_ok (z : Fin n) : ∀ (k : ℕ) (P : St n m) (F : Fu n m), I.Good (P.fn, F.fn) →
    (6 * n + 1) * ((n + 1) * n) ≤ I.keyN (P.fn, F.fn) + k → ∃ X, (rounds D z k P F).val = some X ∧ EFX0G I.v X.fn
  | 0, P, F, hG, hk => by
    have : Nonempty (Fin n) := ⟨z⟩
    have := I.keyN_lt _ hG
    rw [Fintype.card_fin] at this; omega
  | k + 1, P, F, hG, hk => by
    have : Nonempty (Fin n) := ⟨z⟩
    obtain ⟨o, h1, h2⟩ := improve_ok r z hG
    unfold rounds
    rw [Timed.bind_val, Timed.bind_val, h1]
    cases o with
    | inr X => exact ⟨X, rfl, I.finish_efx P.fn hG.1.toIsState X.fn h2⟩
    | inl C =>
      have := I.keyN_mono _ _ hG h2.1 h2.2
      exact rounds_ok z k C.1 C.2 h2.1 (by omega)

end EFX.K4.Run
