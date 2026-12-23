import Lean4k.S8.Load
/-! # What an agent on a walk of loaded agents hands to the next one -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem ZU.frozen {I : Core A G} {P : State A G} {z : A} (h : I.ZU P z) : I.Frozen P z := by
  obtain ⟨hz, u, hu, ha⟩ := h
  exact ⟨_, hz.2, u, ha ▸ I.need_a u _ (I.inU_facts P u hu).2.2.1.2⟩

theorem host_free' (P : State A G) (y : A) (h : I.InS P y ∨ I.InU P y) : I.Free P y :=
  h.elim (fun h => h.1) fun h => (I.inU_facts P y h).2.1

/-- the edge of an option has at least two goods -/
theorem option_two (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsOption P y α) :
    2 ≤ α.T.card := by
  obtain ⟨o, ho, _, _, hT, hh⟩ := I.option_host P hP y hy α h
  by_contra hc
  have h0 := card_pos.2 (I.edge_nonempty _ _ _ hh.1)
  obtain ⟨g, hg⟩ := card_eq_one.1 (by omega : α.T.card = 1)
  exact I.not_needed P hP.valid o ho g (hT (by rw [hg]; exact mem_singleton_self g)) ⟨α.x, hg ▸ hh.1⟩

theorem option_sub (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsOption P y α) :
    α.T ⊆ I.zone P y ∪ α.D := by
  obtain ⟨f, hf, _⟩ := I.deliver_option P hP y hy α h; exact hf.wsub

theorem landing_sub' (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsLanding P y α) :
    α.T ⊆ I.zone P y ∪ α.D := by
  obtain ⟨f, hf⟩ := I.deliver_landing P hP y hy α h; exact hf.wsub

/-- an option whose exit is some `z = z_t` contains `b_z` and a good of `K_z` -/
theorem option_zu (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsOption P y α)
    (hz : I.ZU P α.x) : I.b α.x ∈ α.T ∧ ∃ g ∈ I.K α.x, g ∈ α.T := by
  have h1 := (I.exits P hP y hy α h).1.1
  rw [hz.1.2] at h1
  obtain ⟨h2, g, hg⟩ := I.edge_mild_a α.x α.T hz.1.1 h1 (I.option_two P hP y hy α h)
  exact ⟨h2, g, (mem_inter.1 hg).2, (mem_inter.1 hg).1⟩

/-- the goods of a zone belong to one agent outside `Q⁰` -/
theorem zone_owner (P : State A G) (hP : I.Max2 P) (y y' : A) (hy : ¬ I.InQ0 P y) (hy' : ¬ I.InQ0 P y') (g : G) (h : g ∈ I.zone P y)
    (h' : g ∈ I.zone P y') : y = y' := by
  obtain ⟨x, hx, hg⟩ := (I.mem_zone P y g).1 h
  obtain ⟨x', hx', hg'⟩ := (I.mem_zone P y' g).1 h'
  rw [← I.unique_holder P hP.valid.toIsState hg hg'] at hx'
  exact I.root_unique P hP.toTT y y' x hx hx' hy hy'

theorem base_zone (P : State A G) (y : A) : P y ⊆ I.zone P y := fun g hg =>
  (I.mem_zone P y g).2 ⟨y, Relation.ReflTransGen.refl, hg⟩

variable {P : State A G} {C : A → Option A} {F : I.Frame P C} {L : Ld A G}

open Classical in
/-- what `y` hands on -/
noncomputable def Ld.gv (P : State A G) (L : Ld A G) (y : A) : Finset G := match L.σ y with
  | some α => if y ∈ L.Ch then (if I.InH P α.x then {I.a α.x} else {I.b α.x}) else α.T
  | none => P y

section
variable (hP : I.Max2 P) (h : L.Ok I F)

omit [Fintype G] in
theorem Ld.gv_none {y : A} (e : L.σ y = none) : L.gv I P y = P y := by simp only [Ld.gv, e]
omit [Fintype G] in
theorem Ld.gv_full {y : A} {α : Arc A G} (e : L.σ y = some α) (hc : y ∉ L.Ch) : L.gv I P y = α.T := by simp only [Ld.gv, e, if_neg hc]
theorem Ld.gv_ch {y : A} {α : Arc A G} (e : L.σ y = some α) (hc : y ∈ L.Ch) (hz : I.ZU P α.x) : L.gv I P y = {I.b α.x} := by
  simp only [Ld.gv, e, if_pos hc, if_neg (fun hH : I.InH P α.x => (I.zt_facts' P _ hz.1).2.1 (I.inH_InQ P _ hH))]
theorem Ld.gv_top {y : A} {α : Arc A G} (e : L.σ y = some α) (hc : y ∈ L.Ch) (hz : I.InH P α.x) : L.gv I P y = {I.a α.x} := by
  simp only [Ld.gv, e, if_pos hc, if_pos hz]
omit [Fintype A] [Fintype G] in
theorem Ld.cost_none {y : A} (e : L.σ y = none) : L.cost y = ∅ := by simp only [Ld.cost, e]
omit [Fintype A] [Fintype G] in
theorem Ld.cost_full {y : A} {α : Arc A G} (e : L.σ y = some α) (hc : y ∉ L.Ch) : L.cost y = α.D := by simp only [Ld.cost, e, if_neg hc]
omit [Fintype A] [Fintype G] in
theorem Ld.cost_ch {y : A} {α : Arc A G} (e : L.σ y = some α) (hc : y ∈ L.Ch) : L.cost y = ∅ := by simp only [Ld.cost, e, if_pos hc]

include h
theorem Ld.unl {y : A} (hy : I.Frozen P y) : L.σ y = none := by
  cases e : L.σ y with
  | none => rfl
  | some α => exact absurd hy (I.host_free' P y (h.host y α e))

/-- `z_t` is not loaded, and the next agent is its node -/
theorem Ld.zu_next {z n : A} (hz : I.ZU P z) (hn : L.Nx I F z n) : n = F.nx z ∧ I.InU P n ∧ I.a n = I.a z ∧ L.σ z = none := by
  have e := Ld.unl I h hz.frozen
  rcases hn with ⟨α, h1, _⟩ | ⟨_, _, rfl⟩
  · rw [e] at h1; cases h1
  · obtain ⟨g, hg, hn⟩ := hz.frozen
    have : g = I.a z := singleton_injective (hg.symm.trans hz.1.2)
    subst this
    have := (F.frz z _ hz.1.2 hn).2.2 hz.2
    exact ⟨rfl, this.1, this.2, e⟩

include hP
/-- only `z_t` leads to an agent of `U` that is not loaded -/
theorem Ld.nx_unl {y n : A} (hn : L.Nx I F y n) (hU : I.InU P n) (hs : L.σ n = none) : I.ZU P y := by
  rcases hn with ⟨α, h1, rfl⟩ | ⟨_, hy, rfl⟩
  · rcases h.arc y α h1 with h2 | h2
    · exact absurd hU (I.exits P hP y (h.host y α h1) α h2).2.1
    · have := h.tl y α h1 h2; rw [hs] at this; cases this
  · rcases hy with ⟨g, hg, hn⟩ | hy
    · have hE := (F.frz y g hg hn).1
      have hf := I.inU_facts P _ hU
      have hh : I.Hard P (F.nx y) {g} := ⟨hE, fun h => I.K_ne_single _ h.1.1.1 g h.2.symm⟩
      have ha : g = I.a (F.nx y) := singleton_injective ((hf.2.2.2.2 _).1 hh)
      obtain ⟨z, hz', haz⟩ := hP.top _ hf.2.2.1
      have : z = y := I.unique_holder P hP.valid.toIsState (g := g) (by rw [hz'.2, haz, ha]; simp) (by rw [hg]; simp)
      subst this
      exact ⟨hz', _, hU, haz.symm⟩
    · exfalso
      rcases F.hh y hy with h' | ⟨h', _⟩
      · exact I.hard_not_U P _ _ h'.2 (I.inQ_card P y (I.inH_InQ P y hy)).ge hU
      · exact I.inU_not_Q P _ hU (I.inH_InQ P _ h')

theorem Ld.not_Q0 {y n : A} (hn : L.Nx I F y n) : ¬ I.InQ0 P y := by
  rcases hn with ⟨α, h1, _⟩ | ⟨_, hy, _⟩
  · exact I.host_not_Q0 P y (h.host y α h1)
  · exact I.dom_not_Q0 P hP y (hy.imp id Or.inr)

/-- one step of a walk is one step of an exchange -/
theorem Ld.one {y n : A} (hn : L.Nx I F y n) : I.One P F.nx y n (L.gv I P y) (L.cost y) := by
  rcases hn with ⟨α, h1, rfl⟩ | ⟨h0, hy, rfl⟩
  · have hh := h.host y α h1
    by_cases hc : y ∈ L.Ch
    · obtain ⟨β, h2, h3, ⟨h4, h5⟩ | ⟨h4, h5, h6⟩⟩ := h.ch y hc
      · rw [h1] at h2; cases h2
        exact .cheap α hh h3 h4 h5 rfl (Ld.gv_ch I h1 hc h4) (Ld.cost_ch h1 hc)
      · rw [h1] at h2; cases h2
        exact .top α hh h3 h4 h5 h6 rfl (Ld.gv_top I h1 hc h4.1) (Ld.cost_ch h1 hc)
    · by_cases ho : I.IsOption P y α
      · exact .opt α hh ho rfl (Ld.gv_full I h1 hc) (Ld.cost_full h1 hc)
      · have hl := (h.arc y α h1).resolve_left ho
        refine .land α (hh.resolve_left fun hS => ?_) hl rfl (Ld.gv_full I h1 hc) (Ld.cost_full h1 hc)
        obtain ⟨β, h2, h3⟩ := h.S y hS
        rw [h1] at h2; cases h2; exact ho h3
  · exact .base hy rfl (Ld.gv_none I h0) (Ld.cost_none h0)

theorem Ld.gv_sub {y n : A} (hn : L.Nx I F y n) : L.gv I P y ⊆ I.zone P y ∪ L.cost y := by
  rcases hn with ⟨α, h1, rfl⟩ | ⟨h0, hy, rfl⟩
  · have hh := h.host y α h1
    by_cases hc : y ∈ L.Ch
    · obtain ⟨β, h2, h3, ⟨h4, h5⟩ | ⟨h4, h5, h6⟩⟩ := h.ch y hc
      swap
      · rw [h1] at h2; cases h2
        rw [Ld.gv_top I h1 hc h4.1, singleton_subset_iff]; exact mem_union_left _ h6
      rw [h1] at h2; cases h2
      rw [Ld.gv_ch I h1 hc h4, singleton_subset_iff]
      have h6 := (I.option_zu P hP y hh α h3 h4).1
      rcases mem_union.1 (I.option_sub P hP y hh α h3 h6) with h7 | h7
      · exact mem_union_left _ h7
      · rw [h3.2.1] at h7; exact absurd (mem_inter.1 h7).2 h5
    · rw [Ld.gv_full I h1 hc, Ld.cost_full h1 hc]
      exact (h.arc y α h1).elim (I.option_sub P hP y hh α) (I.landing_sub' P hP y hh α)
  · rw [Ld.gv_none I h0]; exact (I.base_zone P y).trans subset_union_left

/-- if `z_t` gets only `b`, then it gets it from an agent of `Ch` -/
theorem Ld.gv_b {y z : A} (hn : L.Nx I F y z) (hz : I.ZU P z) (hb : L.gv I P y = {I.b z}) :
    y ∈ L.Ch ∧ ∃ α, L.σ y = some α ∧ α.x = z ∧ I.IsOption P y α := by
  rcases hn with ⟨α, h1, rfl⟩ | ⟨h0, hy, rfl⟩
  · have hh := h.host y α h1
    have ho : I.IsOption P y α := (h.arc y α h1).resolve_right fun hl => (I.zt_facts' P _ hz.1).1 (Or.inl hl.1)
    refine ⟨?_, α, h1, rfl, ho⟩
    by_contra hc
    rw [Ld.gv_full I h1 hc] at hb
    have := I.option_two P hP y hh α ho
    rw [hb] at this; simp at this
  · exfalso
    rw [Ld.gv_none I h0] at hb
    rcases hy with ⟨g, hg, hn⟩ | hy
    · have := (F.frz y g hg hn).1
      rw [hz.1.2] at this; exact I.no_need_a _ _ this
    · have := I.inQ_card P y (I.inH_InQ P y hy); rw [hb] at this; simp at this

/-- three goods are handed on only by an arc in full -/
theorem Ld.gv_three {y n : A} (hn : L.Nx I F y n) (h3 : 3 ≤ (L.gv I P y).card) : ∃ α, L.σ y = some α ∧ y ∉ L.Ch ∧ L.gv I P y = α.T := by
  rcases hn with ⟨α, h1, rfl⟩ | ⟨h0, hy, rfl⟩
  · by_cases hc : y ∈ L.Ch
    · simp only [Ld.gv, h1, if_pos hc] at h3; split at h3 <;> simp at h3
    · exact ⟨α, h1, hc, Ld.gv_full I h1 hc⟩
  · exfalso
    rw [Ld.gv_none I h0] at h3
    rcases hy with ⟨g, hg, _⟩ | hy
    · rw [hg] at h3; simp at h3
    · have := I.inQ_card P y (I.inH_InQ P y hy); omega

/-- (E4) along a walk -/
theorem Ld.noK {y z y' n' : A} (hn : L.Nx I F y z) (hz : I.ZU P z) (hb : L.gv I P y = {I.b z}) (hn' : L.Nx I F y' n')
    (h3 : 3 ≤ (L.gv I P y').card) : ¬ I.K z ⊂ L.gv I P y' := by
  obtain ⟨hc, α, h1, rfl, _⟩ := Ld.gv_b I hP h hn hz hb
  obtain ⟨β, h4, h5, h6⟩ := Ld.gv_three I hP h hn' h3
  rw [h6]; exact h.safe y hc α h1 hz y' β h4 h5
end

/-- the map is a function, so two agents on the same walk are comparable -/
theorem Ld.reach_total {x y y' : A} (h1 : L.Reach I F x y) (h2 : L.Reach I F x y') : L.Reach I F y y' ∨ L.Reach I F y' y :=
  Relation.ReflTransGen.total_of_right_unique (fun _ _ _ h h' => Ld.nx_fun I h h') h1 h2

/-- two different agents on a walk do not have the same next agent -/
theorem Ld.nx_inj (ha : L.Acyc I F) {x y y' z : A} (h1 : L.Reach I F x y) (h2 : L.Reach I F x y') (hy : L.Nx I F y z) (hy' : L.Nx I F y' z) :
    y = y' := by
  have key : ∀ y y', L.Reach I F y y' → L.Nx I F y z → L.Nx I F y' z → y = y' := fun y y' h hy hy' => by
    rcases Relation.ReflTransGen.cases_head h with e | ⟨w, hw, hr⟩
    · exact e
    · rw [Ld.nx_fun I hw hy] at hr
      exact absurd (Relation.TransGen.tail' hr hy') (ha z)
  rcases Ld.reach_total I h1 h2 with h' | h'
  · exact key y y' h' hy hy'
  · exact (key y' y h' hy' hy).symm

end Core
end EFX.K4
