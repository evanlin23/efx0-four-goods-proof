import Lean4k.Helpers.w06.Walk
/-! # Cycles (ALGO_TARGET4 5.1, 7.2) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the agents on a cycle of a functional relation: the next agent is a bijection on them -/
theorem cycle_set {A : Type} [Fintype A] [DecidableEq A] (R : A → A → Prop) (hR : ∀ x y y', R x y → R x y' → y = y') (y : A) (hy : Relation.TransGen R y y) :
    ∃ (W : Finset A) (f : A → A), y ∈ W ∧ (∀ x ∈ W, R x (f x) ∧ f x ∈ W ∧ Relation.TransGen R x x) ∧
      (∀ x ∈ W, ∀ x' ∈ W, f x = f x' → x = x') ∧ ∀ x ∈ W, ∃ x' ∈ W, f x' = x := by
  classical
  let f : A → A := fun x => if h : ∃ z, R x z then h.choose else x
  have hf : ∀ x z, R x z → f x = z := fun x z h => by
    have h' : ∃ z, R x z := ⟨z, h⟩
    have : f x = h'.choose := dif_pos h'
    rw [this]; exact hR x _ _ h'.choose_spec h
  let W : Finset A := univ.filter fun x => Relation.TransGen R x x
  have mem : ∀ x, x ∈ W ↔ Relation.TransGen R x x := fun x => by simp [W]
  have step : ∀ x ∈ W, R x (f x) ∧ f x ∈ W := by
    intro x hx
    obtain ⟨z, hz, hzx⟩ := Relation.TransGen.head'_iff.1 ((mem x).1 hx)
    rw [hf x z hz]; exact ⟨hz, (mem z).2 (Relation.TransGen.tail' hzx hz)⟩
  have back : ∀ x ∈ W, ∃ x' ∈ W, f x' = x := by
    intro x hx
    obtain ⟨z, hxz, hz⟩ := Relation.TransGen.tail'_iff.1 ((mem x).1 hx)
    exact ⟨z, (mem z).2 (Relation.TransGen.head' hz hxz), hf z x hz⟩
  refine ⟨W, f, (mem y).2 hy, fun x hx => ⟨(step x hx).1, (step x hx).2, (mem x).1 hx⟩, ?_, back⟩
  have hinj : Set.InjOn f W := by
    refine injOn_of_surjOn_of_card_le f (s := W) (t := W) (fun x hx => (step x hx).2) (fun x hx => ?_) le_rfl
    obtain ⟨x', h1, h2⟩ := back x hx
    exact ⟨x', h1, h2⟩
  exact fun x hx x' hx' e => hinj hx hx' e

section
variable (P : State A G) (hP : I.Max2 P) (C : A → Option A) (F : I.Frame P C) (L : Ld A G) (h : L.Ok I F)
include hP h

/-- the exchange along a cycle -/
theorem cycle_run (y : A) (hy : Relation.TransGen (L.Nx I F) y y) : ∃ (W : Finset A) (tg : A → A) (gv D : A → Finset G),
    I.Run F ∅ (fun _ => ∅) W tg gv D ∧ y ∈ W ∧ (∀ x ∈ W, L.Nx I F x (tg x)) ∧ (∀ x ∈ W, ∃ x' ∈ W, tg x' = x) ∧
      ∀ x ∈ W, ∀ α, L.σ x = some α → x ∉ L.Ch → gv x = α.T := by
  classical
  obtain ⟨W, tg, hyW, hW, hinj, hback⟩ := cycle_set (L.Nx I F) (fun _ _ _ => Ld.nx_fun I) y hy
  refine ⟨W, tg, L.gv I P, L.cost, ?_, hyW, fun x hx => (hW x hx).1, hback, fun x _ α h h' => Ld.gv_full I h h'⟩
  refine ⟨by simp, by simp, by simp, by simp, fun x _ x' _ hne => h.dj x x' hne, fun x hx => Ld.one I hP h (hW x hx).1, hinj, by simp,
    fun x hx => Or.inr (hback x hx), fun x hx _ => (hW x hx).2.1, fun x hx _ => (hW x hx).2.1, ?_⟩
  intro z hz hh x hx h3
  obtain ⟨y', hy', e1, e2⟩ : ∃ y' ∈ W, tg y' = z ∧ L.gv I P y' = {I.b z} := hh.resolve_left fun h' => by simp at h'
  exact Ld.noK I hP h (e1 ▸ (hW y' hy').1) hz e2 (hW x hx).1 h3

/-- a cycle with an option in full -/
theorem cycle_opt (y : A) (hy : Relation.TransGen (L.Nx I F) y y) (α : Arc A G) (h1 : L.σ y = some α) (h2 : I.IsOption P y α) (h3 : y ∉ L.Ch) :
    False := by
  obtain ⟨W, tg, gv, D, hR, hyW, hN, _, hg⟩ := I.cycle_run P hP C F L h y hy
  exact I.run_strict P hP C F _ _ W tg gv D hR y hyW (Or.inl ⟨h.host y α h1, α, h2, Ld.nx_fun I (hN y hyW) (Or.inl ⟨α, h1, rfl⟩), hg y hyW α h1 h3⟩)

/-- a cycle does not consist of frozen agents and members of `H` only -/
theorem cycle_loaded (y : A) (hy : Relation.TransGen (L.Nx I F) y y) : ∃ m, (L.σ m).isSome ∧ Relation.TransGen (L.Nx I F) m m := by
  by_contra hno
  push Not at hno
  obtain ⟨W, f, hyW, hW, _, _⟩ := cycle_set (L.Nx I F) (fun _ _ _ => Ld.nx_fun I) y hy
  have hn : ∀ x ∈ W, L.σ x = none ∧ (I.Frozen P x ∨ I.InH P x) ∧ F.nx x ∈ W := fun x hx => by
    have hs : L.σ x = none := by
      by_contra hc
      exact hno x (Option.isSome_iff_ne_none.2 hc) (hW x hx).2.2
    rcases (hW x hx).1 with ⟨α, h1, _⟩ | ⟨_, h1, h2⟩
    · rw [hs] at h1; cases h1
    · exact ⟨hs, h1, h2 ▸ (hW x hx).2.1⟩
  have hfz : ∀ x ∈ W, ¬ I.Frozen P x := by
    intro x hx hfx
    have key : ∀ k, F.nx^[k] x ∈ W ∧ I.Frozen P (F.nx^[k] x) := by
      intro k
      induction k with
      | zero => exact ⟨hx, hfx⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        have h1 := (hn _ ih.1).2.2
        refine ⟨h1, (hn _ h1).2.1.resolve_right fun hH => ?_⟩
        obtain ⟨g, hg, hgn⟩ := ih.2
        exact (I.lemma4_4a P hP _ (I.inH_InQ P _ hH)).2.1 g (F.frz _ g hg hgn).1
    obtain ⟨r, _, h2, _⟩ := I.frozen_walk P hP F.nx (fun y g h1 h2 => ⟨(F.frz y g h1 h2).1, (F.frz y g h1 h2).2.1⟩) x
    exact h2 (key r).2
  obtain ⟨x, hx, hmin⟩ := exists_min_image W F.rk ⟨y, hyW⟩
  have hH := (hn x hx).2.1.resolve_left (hfz x hx)
  have h1 := (hn x hx).2.2
  rcases F.hh x hH with h2 | ⟨_, _, h2⟩
  · exact h2.1 (I.inH_InQ P _ ((hn _ h1).2.1.resolve_left (hfz _ h1)))
  · have := hmin _ h1; omega

/-- a cycle through an agent of `S` -/
theorem cycle_S (y : A) (hy : Relation.TransGen (L.Nx I F) y y) (hS : I.InS P y) : False := by
  obtain ⟨W, tg, gv, D, hR, hyW, _, hb, _⟩ := I.cycle_run P hP C F L h y hy
  obtain ⟨x, hx, e⟩ := hb y hyW
  exact I.run_strict P hP C F _ _ W tg gv D hR x hx (Or.inr (e ▸ hS))

/-- **7.2**: a cycle through the last main `v`, whose arc is carried out in full. Reason: if there is no option in full on the cycle, then `v` lands, and
the first option after it belongs to a soft agent of `Ch`. Another lazy agent also leads to it by landings, against `land_unique`. -/
theorem cycle_main (v : A) (hv : I.Lazy P v) (hc : v ∉ L.Ch) (hs : (L.σ v).isSome) (hch : L.Chs I P (· = v)) :
    ¬ Relation.TransGen (L.Nx I F) v v := by
  intro hy
  obtain ⟨W, f, hvW, hW, _, hback⟩ := cycle_set (L.Nx I F) (fun _ _ _ => Ld.nx_fun I) v hy
  have fx : ∀ x ∈ W, ∀ α, L.σ x = some α → f x = α.x := fun x hx α h => Ld.nx_fun I (hW x hx).1 (Or.inl ⟨α, h, rfl⟩)
  have notSoft : ∀ w, I.Lazy P w → ¬ I.Soft P w := fun w hw hs => I.K_ne_single w hw.1.1 _ (hw.2.symm.trans hs.2.2)
  -- a chain of landings to a lazy agent is empty
  have toLazy : ∀ u w, I.Lazy P w → L.Chain I P u w → u = w := fun u w hw hc => by
    rcases Relation.ReflTransGen.cases_tail hc with e | ⟨x, _, α, _, hl, e⟩
    · exact e.symm
    · exact absurd (e ▸ hl.1) (notSoft w hw)
  -- two chains to the same agent
  have uniq : ∀ m u w, L.Chain I P u m → L.Chain I P w m → L.Chain I P u w ∨ L.Chain I P w u := by
    intro m u w hu hw
    induction hu with
    | refl => exact Or.inr hw
    | @tail x z hux hxz ih =>
      rcases Relation.ReflTransGen.cases_tail hw with e | ⟨x', hwx', hx'z⟩
      · subst e; exact Or.inl (hux.tail hxz)
      · obtain ⟨α, h1, h2, h3⟩ := hxz
        obtain ⟨α', h1', h2', h3'⟩ := hx'z
        obtain rfl := Ld.land_unique I hP h x x' α α' h1 h1' h2 h2' (h3.symm.trans h3')
        exact ih hwx'
  -- the first agent after `v` that does not land
  obtain ⟨m, hmW, hvm, α, hα, hnl⟩ : ∃ m ∈ W, L.Chain I P v m ∧ ∃ α, L.σ m = some α ∧ ¬ I.IsLanding P m α := by
    by_contra hno
    push Not at hno
    have key : ∀ x, Relation.ReflTransGen (L.Nx I F) v x → x ∈ W ∧ L.Chain I P v x ∧ (L.σ x).isSome := by
      intro x hx
      induction hx with
      | refl => exact ⟨hvW, Relation.ReflTransGen.refl, hs⟩
      | @tail x z _ hz ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 h3
        have hl := hno x h1 h2 α hα
        obtain rfl := Ld.nx_fun I hz (Or.inl ⟨α, hα, rfl⟩)
        exact ⟨fx x h1 α hα ▸ (hW x h1).2.1, h2.tail ⟨α, hα, hl, rfl⟩, h.tl x α hα hl⟩
    obtain ⟨x, hvx, hxv⟩ := Relation.TransGen.tail'_iff.1 hy
    obtain ⟨h1, h2, h3⟩ := key x hvx
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 h3
    have hl := hno x h1 h2 α hα
    have e := Ld.nx_fun I hxv (Or.inl ⟨α, hα, rfl⟩)
    exact notSoft v hv (e ▸ hl.1)
  have ho := (h.arc m α hα).resolve_right hnl
  have hcm : m ∈ L.Ch := by
    by_contra hc'
    exact I.cycle_opt P hP C F L h m (hW m hmW).2.2 α hα ho hc'
  rcases hch m hcm with hS | ⟨w, hw, hwv, hwm⟩
  · exact I.cycle_S P hP C F L h m (hW m hmW).2.2 hS
  · rcases uniq m v w hvm hwm with h1 | h1
    · exact hwv (toLazy v w hw h1).symm
    · exact hwv (toLazy w v hv h1)
end

end Core
end EFX.K4
