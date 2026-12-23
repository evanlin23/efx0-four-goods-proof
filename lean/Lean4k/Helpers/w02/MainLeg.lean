import Lean4k.S8.Inv
/-! # The leg of a loaded agent: the last giver before the first `z_t`

The walk from the exit of the last giver `m` to `z = z_t` may pass members of `H` (`Frame.HZ`): a member `q` of `H` whose base is a hard edge of `z` has
`nx q = z`. If the exit is `z` itself, the walk is empty. -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- from `x` the walk stays in `H` until it is at an agent `z_t` with `U_t ≠ ∅` (`x` may be `z_t` itself) -/
def Frame.HZ {I : Core A G} {P : State A G} {C : A → Option A} (F : I.Frame P C) (x : A) : Prop :=
  ∃ z, Relation.ReflTransGen (fun p q => I.InH P p ∧ q = F.nx p) x z ∧ I.ZU P z

/-- `x` is `z_t`, or a member of `H` -/
theorem Frame.HZ.cases {P : State A G} {C : A → Option A} {F : I.Frame P C} {x : A} (h : F.HZ x) : I.ZU P x ∨ I.InH P x := by
  obtain ⟨z, h1, h2⟩ := h
  rcases Relation.ReflTransGen.cases_head h1 with rfl | ⟨_, h3, _⟩
  · exact Or.inl h2
  · exact Or.inr h3.1

/-- the same with the nonempty walk spelled out; the second alternative is `HZ P F.nx x` of `S8/Run`, unfolded -/
theorem Frame.HZ.split {P : State A G} {C : A → Option A} {F : I.Frame P C} {x : A} (h : F.HZ x) :
    I.ZU P x ∨ (I.InH P x ∧ ∃ z, I.ZU P z ∧ Relation.ReflTransGen (fun p q => I.InH P p ∧ q = F.nx p) x z) :=
  (Frame.HZ.cases I h).imp id fun hH => ⟨hH, let ⟨z, h1, h2⟩ := h; ⟨z, h2, h1⟩⟩

variable {P : State A G} {C : A → Option A} {F : I.Frame P C} {L : Ld A G}

/-- the walk from the loaded agent `v` (in `S`, or anywhere in `U`) meets a last giver `m` before it passes any `z_t` -/
theorem Ld.last_giver (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (h : L.Ok I F) (ha : L.Acyc I F) (v : A)
    (hv : (L.σ v).isSome) :
    ∃ m β, L.Reach I F v m ∧ L.σ m = some β ∧ I.IsOption P m β ∧ F.HZ β.x ∧ (I.InS P m ∨ L.Chain I P v m) := by
  have wf : WellFounded fun a b => Relation.TransGen (L.Nx I F) b a := by
    have : Std.Irrefl fun a b => Relation.TransGen (L.Nx I F) b a := ⟨ha⟩
    have : IsTrans A fun a b => Relation.TransGen (L.Nx I F) b a := ⟨fun _ _ _ h h' => h'.trans h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  let Goal : Prop := ∃ m β, L.Reach I F v m ∧ L.σ m = some β ∧ I.IsOption P m β ∧ F.HZ β.x ∧ (I.InS P m ∨ L.Chain I P v m)
  have unl : ∀ x, I.Frozen P x ∨ I.InH P x → L.σ x = none := fun x hx => by
    cases e : L.σ x with
    | none => rfl
    | some β =>
      exfalso
      rcases h.host x β e with h1 | h1
      · rcases hx with hx | hx
        · exact h1.1 hx
        · have := I.inQ_card P x (I.inH_InQ P x hx); have := h1.2.2.1; omega
      · exact I.dom_not_U P x (hx.imp id Or.inr) h1
  -- the three states of the walk: a loaded agent, a frozen agent, a member of `H` after a last giver
  have key : ∀ x, L.Reach I F v x →
      ((L.σ x).isSome ∧ (I.InS P x ∨ L.Chain I P v x)) ∨ (I.Frozen P x ∧ ¬ I.ZU P x) ∨
      (I.InH P x ∧ ((∃ m β, L.Reach I F v m ∧ L.σ m = some β ∧ I.IsOption P m β ∧ (I.InS P m ∨ L.Chain I P v m) ∧
        Relation.ReflTransGen (fun p q => I.InH P p ∧ q = F.nx p) β.x x))) → Goal := by
    intro x
    induction x using wf.induction with
    | _ x ih =>
      intro hx hs
      have go : ∀ y, L.Nx I F x y → _ := fun y hy => ih y (Relation.TransGen.single hy) (hx.tail hy)
      have inS : ∀ y, L.Nx I F x y → I.InS P y → Goal := fun y hy hS => by
        obtain ⟨γ, h1, _⟩ := h.S y hS
        exact go y hy (Or.inl ⟨by rw [h1]; rfl, Or.inl hS⟩)
      rcases hs with ⟨hl, hc⟩ | ⟨hf, hnz⟩ | ⟨hH, m, β, m1, m2, m3, m4, m5⟩
      · obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.1 hl
        have hn : L.Nx I F x β.x := Or.inl ⟨β, hβ, rfl⟩
        rcases h.arc x β hβ with ho | hld
        · have hhost := h.host x β hβ
          have hex := I.exits P hP x hhost β ho
          by_cases hz : I.ZU P β.x
          · exact ⟨x, β, hx, hβ, ho, ⟨β.x, .refl, hz⟩, hc⟩
          rcases I.live_cases P hP.toTT h0 _ (I.hard_live P _ _ hex.1) with h' | h' | h' | h'
          · exact go _ hn (Or.inr (Or.inl ⟨h', hz⟩))
          · exact inS _ hn h'
          · have hH : I.InH P β.x := by by_contra hn'; exact ho.1 ⟨h', hn'⟩
            exact go _ hn (Or.inr (Or.inr ⟨hH, x, β, hx, hβ, ho, hc, .refl⟩))
          · exact absurd h' hex.2.1
        · refine go _ hn (Or.inl ⟨h.tl x β hβ hld, Or.inr ?_⟩)
          have hxU : ¬ I.InS P x := fun hS => by
            -- agents of `S` have options
            obtain ⟨γ, h1, h2⟩ := h.S x hS
            rw [hβ] at h1; cases h1
            exact (I.exits P hP x (Or.inl hS) β h2).2.1 (Or.inl hld.1)
          exact (hc.resolve_left hxU).tail ⟨β, hβ, hld, rfl⟩
      · obtain ⟨g, hg, hn⟩ := id hf
        have hy : L.Nx I F x (F.nx x) := Or.inr ⟨unl x (Or.inl hf), Or.inl hf, rfl⟩
        have hE := (F.frz x g hg hn).1
        have hh : I.Hard P (F.nx x) {g} := ⟨hE, fun h => I.K_ne_single _ h.1.1.1 g h.2.symm⟩
        rcases I.live_cases P hP.toTT h0 _ (I.hard_live P _ _ hh) with h' | h' | h' | h'
        · refine go _ hy (Or.inr (Or.inl ⟨h', fun hz => ?_⟩))
          rw [hz.1.2] at hE; exact I.no_need_a _ g hE
        · exact inS _ hy h'
        · exact absurd hE ((I.lemma4_4a P hP _ h').2.1 g)
        · -- only `z_t` leads to an agent of `U`
          exfalso
          have hu := I.inU_facts P _ h'
          have e : g = I.a (F.nx x) := singleton_injective ((hu.2.2.2.2 _).1 hh)
          obtain ⟨z, hz, haz⟩ := hP.top _ hu.2.2.1
          have : z = x := I.unique_holder P hP.valid.toIsState (g := g)
            (by rw [hz.2, haz, e]; exact mem_singleton_self _) (by rw [hg]; exact mem_singleton_self _)
          subst this
          exact hnz ⟨hz, _, h', haz.symm⟩
      · have hy : L.Nx I F x (F.nx x) := Or.inr ⟨unl x (Or.inr hH), Or.inr hH, rfl⟩
        have m6 := m5.tail ⟨hH, rfl⟩
        rcases F.hh x hH with h' | ⟨h', _⟩
        · by_cases hz : I.ZU P (F.nx x)
          · exact ⟨m, β, m1, m2, m3, ⟨_, m6, hz⟩, m4⟩
          rcases I.hard_owner P hP.toTT _ _ h'.2 (I.inQ_card P x (I.inH_InQ P x hH)).ge with h2 | h2 | h2
          · exact go _ hy (Or.inr (Or.inl ⟨h2, hz⟩))
          · exact inS _ hy h2
          · exact absurd h2 h'.1
        · exact go _ hy (Or.inr (Or.inr ⟨h', m, β, m1, m2, m3, m4, m6⟩))
  exact key v .refl (Or.inl ⟨hv, Or.inr .refl⟩)

/-- `main_leg` with the exit `β.x` in `ZU`, or in `H` with a walk inside `H` to an agent of `ZU` -/
theorem main_leg_proof (P : State A G) (C : A → Option A) (h : I.Ctx P C) (F : I.Frame P C) (L : Ld A G) (hb : A → Finset G) (v : A)
    (hi : I.PInv F L hb v) (α : Arc A G) (hok : (L.add v α).Ok I F) (hac : (L.add v α).Acyc I F) :
    ∃ m β v', (L.add v α).Reach I F v m ∧ (L.add v α).σ m = some β ∧ I.IsOption P m β ∧ F.HZ β.x ∧
      (I.InS P m ∨ (L.add v α).Chain I P v m) ∧
      (L.add v α).Reach I F m v' ∧ I.Lazy P v' ∧ v' ≠ v ∧ L.σ v' = none := by
  have hP := h.toOptimal.max2
  have : Nonempty A := ⟨v⟩
  have h0 := (I.lemma4_9 P hP (h.ns P hP.toTT)).2
  have sv : (L.add v α).σ v = some α := Function.update_self ..
  obtain ⟨m, β, h1, h2, h3, h4, h5⟩ := Ld.last_giver I hP h0 hok hac v (by rw [sv]; rfl)
  have hn : (L.add v α).Nx I F m β.x := Or.inl ⟨β, h2, rfl⟩
  obtain ⟨n, h6, h7, h8⟩ := Ld.end_exists I hP h0 hok hac m β.x hn
  have hnv : n ≠ v := fun e => by rw [e, sv] at h8; cases h8
  have h10 : (L.add v α).σ n = L.σ n := Function.update_of_ne hnv _ _
  have h9 : L.σ n = none := h10.symm.trans h8
  refine ⟨m, β, n, h1, h2, h3, h4, h5, .head hn h6, h7.resolve_left fun hs => ?_, hnv, h9⟩
  have := hi.soft n hs; rw [h9] at this; cases this

end Core
end EFX.K4
