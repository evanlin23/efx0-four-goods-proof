import Lean4k.S8.Soft
import Lean4k.S8.Step
import Lean4k.S8.StepLeg
import Lean4k.S6.L6_2
/-! # The path ends (ALGO_TARGET4, Section 7): the contradiction -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- all soft agents can be loaded -/
theorem load_all (P : State A G) (C : A → Option A) (h : I.Ctx P C) (F : I.Frame P C) :
    ∃ L hb, I.Inv F L hb ∧ L.Ch = ∅ ∧ ∀ j, I.Soft P j → (L.σ j).isSome := by
  classical
  obtain ⟨L, hb, hi, hc, _⟩ := I.load_init P C h F
  have key : ∀ k (L : Ld A G) (hb : A → Finset G), I.Inv F L hb → L.Ch = ∅ → (univ.filter fun j => L.σ j = none).card = k →
      ∃ L hb, I.Inv F L hb ∧ L.Ch = ∅ ∧ ∀ j, I.Soft P j → (L.σ j).isSome := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro L hb hi hc hk
      by_cases hall : ∀ j, I.Soft P j → (L.σ j).isSome
      · exact ⟨L, hb, hi, hc, hall⟩
      push Not at hall
      obtain ⟨v, hv, hn⟩ := hall
      have hn : L.σ v = none := by simpa using hn
      obtain ⟨α, hb', hi'⟩ := I.load_soft P C h F L hb hi hc v hv hn
      exact ih _ (hk ▸ Ld.add_lt L v α hn) _ hb' hi' hc rfl
  exact key _ L hb hi hc rfl

/-- one more main -/
theorem path_step (P : State A G) (C : A → Option A) (h : I.Ctx P C) (F : I.Frame P C) (L : Ld A G) (hb : A → Finset G) (v : A)
    (hi : I.PInv F L hb v) : ∃ L' hb' v', I.PInv F L' hb' v' ∧ ∃ α, L'.σ = (L.add v α).σ := by
  classical
  let Ad : Arc A G → Prop := fun α => (I.IsOption P v α ∨ I.IsLanding P v α) ∧ α.D ⊆ pile P hb
  have hex : ∃ k, ∃ α, Ad α ∧ α.D.card = k := by
    obtain ⟨α, h1, h2⟩ := I.main_arc P C h F L hb v hi
    exact ⟨_, α, ⟨h1, h2⟩, rfl⟩
  obtain ⟨α, ⟨h1, h2⟩, h3⟩ := Nat.find_spec hex
  have hmin : ∀ β, (I.IsOption P v β ∨ I.IsLanding P v β) → β.D ⊆ pile P hb → ¬ β.D ⊂ α.D := fun β hβ hβ' hlt => by
    have := Nat.find_min' hex ⟨β, ⟨hβ, hβ'⟩, rfl⟩
    have := card_lt_card hlt; omega
  obtain ⟨a1, a2, a3⟩ := I.main_add P C h F L hb v hi α h1 h2
  obtain ⟨m, β, v', b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := I.main_leg P C h F L hb v hi α h1 h2 a1 a2
  have hP := h.toOptimal.max2
  have c2 := I.main_nch P C h F L hb v hi α a2 m b1
  have hC : C m = none := by
    by_contra hne
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    have hl := (h.csys.com m x hx).1
    rcases b5 with hS | hS
    · exact I.host_not_Q0 P m (Or.inl hS) |> fun _ => I.dom_not_U P m (Or.inr (Or.inl hS)) (Or.inr hl)
    · rcases Relation.ReflTransGen.cases_tail hS with e | ⟨y, _, γ, _, hγ, e⟩
      · have := (hi.ok.com m x hx).1
        rw [e, hi.un] at this; cases this
      · have hs := e ▸ hγ.1
        exact I.K_ne_single m hs.1.1 _ (hl.2.symm.trans hs.2.2)
  have mono : ∀ x y, L.Nx I F x y → (L.add v α).Nx I F x y := by
    intro x y hxy
    have hxv : x ≠ v := by
      rintro rfl
      rcases hxy with ⟨γ, hγ, _⟩ | ⟨_, hf, _⟩
      · rw [hi.un] at hγ; cases hγ
      · exact I.dom_not_U P x (hf.imp id Or.inr) (Or.inr hi.lz)
    have h3 : (L.add v α).σ x = L.σ x := Function.update_of_ne hxv _ _
    unfold Ld.Nx at hxy ⊢
    rw [h3]; exact hxy
  have hvm : (L.add v α).Reach I F v v' := b1.trans b6
  have hsoft : ∀ j, I.Soft P j → ((L.add v α).σ j).isSome := by
    intro j hj
    by_cases e : j = v
    · subst e; simp [Ld.add]
    · simpa [Ld.add, Function.update_of_ne e] using hi.soft j hj
  have hun : (L.add v α).σ v' = none := by simpa [Ld.add, Function.update_of_ne b8] using b9
  have hchs : (L.add v α).Chs I P fun _ => False := fun l hl => (a3 l hl).imp id fun ⟨w, h1, _, h3⟩ => ⟨w, h1, id, h3⟩
  have hrc : ∀ l ∈ L.Ch, (L.add v α).Reach I F l v' := fun l hl => (Relation.ReflTransGen.mono mono _ _ (hi.rc l hl)).trans hvm
  by_cases hr : I.Rel F β
  · obtain ⟨hb', d1, d2⟩ := I.main_hold P C h F L hb v hi α h1 h2 hmin m β b5 b2 b3 hr c2
    refine ⟨(L.add v α).chp m, hb', v', ⟨⟨I.chp_ok P C F hP (L.add v α) a1 m β b2 b3 hr hC c2, d1, a2, ?_, d2⟩, hsoft, b7, hun, ?_⟩, α, rfl⟩
    · intro l hl
      rcases mem_insert.1 hl with rfl | hl
      · exact b5.imp id fun h' => ⟨v, hi.lz, id, h'⟩
      · exact hchs l hl
    · intro l hl
      rcases mem_insert.1 hl with rfl | hl
      · exact b6
      · exact hrc l hl
  · -- the exit of `m` is in `H`, and there is no cost: then `m = v`, and nothing changes
    have hD0 : β.D = ∅ := by
      rcases b4 with b4 | b4
      · exact absurd (Or.inl ⟨b4, (I.main_b P C h F L hb v hi α h1 h2 m b1 β b2 b3 b4 b5).1⟩) hr
      · by_contra hne; exact hr (Or.inr ⟨b4, hne⟩)
    have hmv : m = v := by
      by_contra hne
      refine I.cost_ne P hP m (b5.imp id fun h' => ?_) β b3 hD0
      rcases Relation.ReflTransGen.cases_tail h' with e | ⟨y, _, γ, _, hγ, e⟩
      · exact absurd e hne
      · exact e ▸ hγ.1
    subst hmv
    have : β = α := Option.some.inj (b2.symm.trans (Function.update_self ..))
    subst this
    exact ⟨L.add m β, hb, v', ⟨⟨a1, I.add_hold P C h F L hb m hi β hD0, a2, hchs, hi.gj⟩, hsoft, b7, hun, hrc⟩, β, rfl⟩

/-- Sections 5-7: there is no optimal pair without a valid split -/
theorem path_contradiction [Nonempty A] (P : State A G) (C : A → Option A) (h : I.Ctx P C) (F : I.Frame P C)
    (hU : ∃ u, I.InU P u) : False := by
  classical
  have hP := h.toOptimal.max2 I
  obtain ⟨L, hb, hi, hc, hs⟩ := I.load_all P C h F
  have hv : ∃ v, I.Lazy P v ∧ L.σ v = none := by
    obtain ⟨u, hu⟩ := hU
    have key : ∃ n, I.InU P n ∧ L.σ n = none := by
      cases hσ : L.σ u with
      | none => exact ⟨u, hu, hσ⟩
      | some α =>
        obtain ⟨n, _, h1, h2⟩ := Ld.end_exists I hP h.nonempty_base.2 hi.ok hi.acyc u α.x (Or.inl ⟨α, hσ, rfl⟩)
        exact ⟨n, h1, h2⟩
    obtain ⟨n, h1, h2⟩ := key
    refine ⟨n, h1.resolve_left fun h' => ?_, h2⟩
    have := hs n h'; rw [h2] at this; cases this
  obtain ⟨v, hv, hn⟩ := hv
  have key : ∀ k (L : Ld A G) (hb : A → Finset G) (v : A), I.PInv F L hb v → (univ.filter fun j => L.σ j = none).card = k → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro L hb v hi hk
      obtain ⟨L', hb', v', hi', α, e⟩ := I.path_step P C h F L hb v hi
      exact ih _ (hk ▸ Ld.add_lt L v α hi.un) _ hb' v' hi' (by rw [e])
  exact key _ L hb v ⟨hi, hs, hv, hn, by rw [hc]; simp⟩ rfl

end Core
end EFX.K4
