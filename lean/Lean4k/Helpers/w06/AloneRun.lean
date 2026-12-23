import Lean4k.Helpers.w06.Walk
/-! # The exchange that carries out a walk of loaded agents up to the first node -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)
variable {P : State A G} {C : A → Option A} {F : I.Frame P C} {L : Ld A G}

/-- one step that does not leave an agent `z_t` with `U_t ≠ ∅` -/
def Ld.Rx (F : I.Frame P C) (L : Ld A G) (x y : A) : Prop := L.Nx I F x y ∧ ¬ I.ZU P x

theorem Ld.rx_reach {x y : A} (h : Relation.ReflTransGen (L.Rx I F) x y) : L.Reach I F x y :=
  Relation.ReflTransGen.mono (fun _ _ h => h.1) _ _ h

/-- `s` takes `B` from the pile, and the walk from `s` is carried out up to the first node: then there is no option in full on it -/
theorem alone_run (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (h : L.Ok I F) (ha : L.Acyc I F) (s n : A) (B : Finset G)
    (hs : L.Nx I F s n) (hst : (I.Soft P s ∧ B = I.K s) ∨ (I.ZU P s ∧ B = {I.b s} ∧ I.KOk P s)) (hJ : B ⊆ J P)
    (hd : ∀ y, L.Reach I F s y → Disjoint B (L.cost y)) (hn : ¬ (I.InU P n ∧ L.σ n = none))
    (hK : I.ZU P s → ∀ m β, L.Reach I F n m → L.σ m = some β → ¬ I.K s ⊂ β.T)
    (y : A) (hy : y = s ∨ Relation.ReflTransGen (L.Rx I F) n y) (α : Arc A G) (h1 : L.σ y = some α) (h2 : I.IsOption P y α) (h3 : y ∉ L.Ch) :
    False := by
  classical
  let W : Finset A := univ.filter fun y => y = s ∨ Relation.ReflTransGen (L.Rx I F) n y
  have hW : ∀ y, y ∈ W ↔ y = s ∨ Relation.ReflTransGen (L.Rx I F) n y := fun y => by simp [W]
  have hWr : ∀ y ∈ W, L.Reach I F s y := fun y hy => by
    rcases (hW y).1 hy with rfl | hy
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head hs (Ld.rx_reach I hy)
  have hnx : ∀ y ∈ W, ∃ z, L.Nx I F y z := fun y hy => by
    rcases (hW y).1 hy with rfl | hy
    · exact ⟨n, hs⟩
    · rcases Relation.ReflTransGen.cases_tail hy with e | ⟨x, _, hx⟩
      · subst e; exact (Ld.next I hP h0 h s _ hs).resolve_left hn
      · exact (Ld.next I hP h0 h x y hx.1).resolve_left fun h' => hx.2 (Ld.nx_unl I hP h hx.1 h'.1 h'.2)
  let tg : A → A := fun y => if h : ∃ z, L.Nx I F y z then h.choose else y
  have htg : ∀ y ∈ W, L.Nx I F y (tg y) := fun y hy => by
    simp only [tg, dif_pos (hnx y hy)]; exact (hnx y hy).choose_spec
  have hts : tg s = n := Ld.nx_fun I (htg s ((hW s).2 (Or.inl rfl))) hs
  have back : ∀ y, Relation.ReflTransGen (L.Rx I F) n y → ∃ y' ∈ W, tg y' = y := fun y hy => by
    rcases Relation.ReflTransGen.cases_tail hy with e | ⟨x, hx, hxy⟩
    · exact ⟨s, (hW s).2 (Or.inl rfl), hts.trans e.symm⟩
    · have := (hW x).2 (Or.inr hx)
      exact ⟨x, this, Ld.nx_fun I (htg x this) hxy.1⟩
  have hr : I.Run F {s} (fun _ => B) W tg (L.gv I P) L.cost := by
    refine ⟨?_, ?_, ?_, ?_, fun y _ y' _ hne => h.dj y y' hne, fun y hy => Ld.one I hP h (htg y hy), fun y hy y' hy' e => ?_, fun y hy e => ?_,
      fun y hy => ?_, fun y hy hf => ?_, fun y hy hf => ?_, ?_⟩
    · intro z hz; rw [mem_singleton] at hz; subst hz; exact ⟨(hW z).2 (Or.inl rfl), hst⟩
    · intro z hz z' hz'; rw [mem_singleton] at hz hz'; rw [hz, hz']
    · intro z _; exact hJ
    · intro z _ y hy; exact hd y (hWr y hy)
    · exact Ld.nx_inj I ha (hWr y hy) (hWr y' hy') (htg y hy) (e ▸ htg y' hy')
    · have h5 := htg y hy
      rw [mem_singleton.1 e] at h5
      exact ha s (Relation.TransGen.tail' (hWr y hy) h5)
    · rcases (hW y).1 hy with e | hy
      · exact Or.inl (mem_singleton.2 e)
      · exact Or.inr (back y hy)
    · refine (hW _).2 (Or.inr ?_)
      rcases (hW y).1 hy with e | hy'
      · rw [e, hts]
      · refine hy'.tail ⟨htg y hy, fun hz => ?_⟩
        exact (I.inU_facts P _ (Ld.zu_next I h hz (htg y hy)).2.1).2.1 hf
    · refine (hW _).2 (Or.inr ?_)
      rcases (hW y).1 hy with e | hy'
      · rw [e, hts]
      · refine hy'.tail ⟨htg y hy, fun hz => ?_⟩
        exact I.inU_not_Q P _ (Ld.zu_next I h hz (htg y hy)).2.1 (I.inH_InQ P _ hf)
    · intro z hz hf y hy h3
      rcases hf with ⟨hzs, _⟩ | ⟨y', hy', e, hb⟩
      · rw [mem_singleton] at hzs; subst hzs
        obtain ⟨β, h4, _, h6⟩ := Ld.gv_three I hP h (htg y hy) h3
        rw [h6]
        rcases (hW y).1 hy with e | hy
        · rw [e, Ld.unl I h hz.frozen] at h4; cases h4
        · exact hK hz y β (Ld.rx_reach I hy) h4
      · exact Ld.noK I hP h (e ▸ htg y' hy') hz hb (htg y hy) h3
  have hyW := (hW y).2 hy
  refine I.run_strict P hP C F _ _ W tg _ _ hr y hyW (Or.inl ⟨h.host y α h1, α, h2, ?_, Ld.gv_full I h1 h3⟩)
  exact Ld.nx_fun I (htg y hyW) (Or.inl ⟨α, h1, rfl⟩)

/-- every agent on a chain of landings from an agent of `U` is in `U` -/
theorem Ld.chain_U {u y : A} (h : L.Chain I P u y) : y = u ∨ I.Soft P y := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨x, _, α, _, h1, rfl⟩
  · exact Or.inl e
  · exact Or.inr h1.1

theorem Ld.chain_rx {u y : A} (hu : I.InU P u) (h : L.Chain I P u y) : Relation.ReflTransGen (L.Rx I F) u y := by
  induction h with
  | refl => exact .refl
  | @tail x y hx hxy ih =>
    obtain ⟨α, h1, _, h3⟩ := hxy
    refine ih.tail ⟨Or.inl ⟨α, h1, h3⟩, fun hz => (I.zt_facts' P x hz.1).1 ?_⟩
    rcases Ld.chain_U I hx with e | e
    · exact e ▸ hu
    · exact Or.inl e

/-- the landings from a loaded agent of `U` lead to an option -/
theorem Ld.chain_option (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (h : L.Ok I F) (ha : L.Acyc I F) (u : A)
    (hs : (L.σ u).isSome) : ∃ y α, L.Chain I P u y ∧ L.σ y = some α ∧ I.IsOption P y α := by
  by_contra hno
  push Not at hno
  have key : ∀ y, L.Reach I F u y → L.Chain I P u y ∧ (L.σ y).isSome := fun y hy => by
    induction hy with
    | refl => exact ⟨.refl, hs⟩
    | @tail x y _ hxy ih =>
      obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 ih.2
      have hl := (h.arc x α hα).resolve_left (hno x α ih.1 hα)
      have e : y = α.x := Ld.nx_fun I hxy (Or.inl ⟨α, hα, rfl⟩)
      subst e
      exact ⟨ih.1.tail ⟨α, hα, hl, rfl⟩, h.tl x α hα hl⟩
  obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 hs
  have hx : L.Nx I F u α.x := Or.inl ⟨α, hα, rfl⟩
  obtain ⟨n, hn, _, hn'⟩ := Ld.end_exists I hP h0 h ha u _ hx
  have := (key n (Relation.ReflTransGen.head hx hn)).2
  rw [hn'] at this; cases this

/-- 5.2 along two chains of landings -/
theorem Ld.chain_meet (hP : I.Max2 P) (h : L.Ok I F) {u v y : A} (h1 : L.Chain I P u y) (h2 : L.Chain I P v y) :
    L.Chain I P u v ∨ L.Chain I P v u := by
  induction h1 with
  | refl => exact Or.inr h2
  | @tail x y hx hxy ih =>
    rcases Relation.ReflTransGen.cases_tail h2 with e | ⟨x', hx', hxy'⟩
    · subst e; exact Or.inl (hx.tail hxy)
    · obtain ⟨α, a1, a2, a3⟩ := hxy
      obtain ⟨β, b1, b2, b3⟩ := hxy'
      have := Ld.land_unique I hP h x x' α β a1 b1 a2 b2 (a3.symm.trans b3)
      subst this; exact ih hx'

end Core
end EFX.K4
