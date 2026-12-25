import Lean4k.Loading.Hold
/-! # Path: where walks end, and which agents can be released -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem ZU.succ {I : Core A G} {P : State A G} {s : A → A} {z : A} (hs : I.Succ P s) (hz : I.ZU P z) : I.InU P (s z) ∧ I.a (s z) = I.a z := by
  obtain ⟨g, hg, hn⟩ := hz.frozen
  exact (hs z _ hz.1.2 (by rwa [singleton_injective (hz.1.2.symm.trans hg)])).2.2 hz.2

/-- a frozen agent whose successor is in `U` is an agent `z_t` with `U_t ≠ ∅` -/
theorem frozen_into_U (P : State A G) (hP : I.Regular P) (s : A → A) (hs : I.Succ P s) (c : A) (hc : I.Frozen P c) (hU : I.InU P (s c)) : I.ZU P c := by
  obtain ⟨g, hg, hn⟩ := hc
  have hE := (hs c g hg hn).1
  have hf := I.inU_facts P _ hU
  have hga : {g} = ({I.a (s c)} : Finset G) := (hf.2.2.2.2 {g}).1 ⟨hE, fun h => I.K_ne_single _ hf.1.1 g h.2.symm⟩
  obtain rfl := singleton_injective hga
  obtain ⟨z, hz, ha, _, _, huq⟩ := I.zt_facts P hP _ ⟨_, hf.2.2.1, rfl⟩
  obtain rfl := huq c (by rw [hg]; exact mem_singleton_self _)
  exact ⟨hz, _, hU, ha.symm⟩

section
variable {I} {P : State A G} {C : A → Option A} {s : A → A} {σ : A → Option (Arc A G)} {R : Finset A}

theorem Acyc.wf (ac : I.Acyc P s σ) : WellFounded fun x y => Relation.TransGen (I.Step P s σ) y x := by
  have : Std.Irrefl fun x y => Relation.TransGen (I.Step P s σ) y x := ⟨fun q => ac q⟩
  have : IsTrans A fun x y => Relation.TransGen (I.Step P s σ) y x := ⟨fun _ _ _ h h' => h'.trans h⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

/-- the next agent on a walk is frozen, in `S` or in `U` -/
theorem Load.next_cases (L : I.Load P σ R) (hP : I.Maximal P) (hs : I.Succ P s) (y : A) (h : I.Act P σ y) :
    I.Frozen P (nx s σ y) ∨ I.InS P (nx s σ y) ∨ I.InU P (nx s σ y) := by
  obtain ⟨hq, h | h | h⟩ := (L.gift (s := s) y h).gets hP hs
  · rcases I.live_cases P hP.toRegular _ (I.hard_live P _ _ h) with h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), absurd h hq]
  · exact Or.inr (Or.inr (Or.inl h.1))
  · exact Or.inl h.1.frozen

/-- **walks end** in an agent of `U` that is not loaded, if all agents of `S` are loaded -/
theorem Load.end (L : I.Load P σ R) (ac : I.Acyc P s σ) (hP : I.Maximal P) (hs : I.Succ P s) (hS : ∀ m, I.InS P m → σ m ≠ none) (y : A)
    (h : I.Act P σ y) : ∃ e, I.Reach P s σ y e ∧ I.InU P e ∧ σ e = none := by
  induction y using ac.wf.induction with
  | _ y ih =>
    have hst := (L.step_iff (s := s) y _).2 ⟨h, rfl⟩
    by_cases hx : I.Act P σ (nx s σ y)
    · obtain ⟨e, h1, h2⟩ := ih _ (.single hst) hx
      exact ⟨e, .head hst h1, h2⟩
    · have h0 : σ (nx s σ y) = none := by by_contra h; exact hx (Or.inl h)
      rcases L.next_cases hP hs y h with h' | h' | h'
      exacts [absurd (Or.inr h') hx, absurd h0 (hS _ h'), ⟨_, .single hst, h', h0⟩]

/-- an agent `z_t` is not the successor of a frozen agent -/
theorem Load.into_zt (hs : I.Succ P s) (y : A) (h : I.Act P σ y) (hz : I.Zt P (nx s σ y)) : ∃ α, σ y = some α ∧ α.x = nx s σ y := by
  cases e : σ y with
  | some α => exact ⟨α, rfl, by simp [nx, e]⟩
  | none =>
    obtain ⟨g, hg, hn⟩ := h.resolve_left fun h => h e
    simp only [nx, e] at hz
    have := (hs y g hg hn).1
    rw [hz.2] at this; exact absurd this (I.no_need_a _ _)

/-- **the first leg**: the walk from a loaded lazy agent `v` lands on soft agents, then passes agents of `S` and frozen agents, and comes to an arc
whose exit is some `z_t` with `U_t ≠ ∅`. The owner of this arc is in `S`, or the walk landed on it, or it is `v`. -/
theorem Load.leg (L : I.Load P σ R) (ac : I.Acyc P s σ) (hP : I.Maximal P) (hs : I.Succ P s) (hS : ∀ m, I.InS P m → σ m ≠ none)
    (sx : ∀ m α, σ m = some α → I.InS P m → ¬ I.Soft P α.x) (v : A) (hv : σ v ≠ none) :
    ∃ m α, σ m = some α ∧ I.ZU P α.x ∧ (I.InS P m ∨ Relation.ReflTransGen (I.Land P σ) v m) ∧ I.Reach P s σ v m := by
  have main : ∀ y, I.Reach P s σ v y → (σ y ≠ none ∧ (I.InS P y ∨ Relation.ReflTransGen (I.Land P σ) v y)) ∨ (I.Frozen P y ∧ ¬ I.ZU P y) →
      ∃ m α, σ m = some α ∧ I.ZU P α.x ∧ (I.InS P m ∨ Relation.ReflTransGen (I.Land P σ) v m) ∧ I.Reach P s σ v m := by
    intro y
    induction y using ac.wf.induction with
    | _ y ih =>
      intro hr h
      have hA : I.Act P σ y := h.imp (·.1) (·.1)
      have hst := (L.step_iff (s := s) y _).2 ⟨hA, rfl⟩
      have go := ih _ (.single hst) (hr.tail hst)
      rcases h with ⟨hl, h⟩ | ⟨hf, hz⟩
      · obtain ⟨α, e⟩ := Option.ne_none_iff_exists'.1 hl
        have ex : nx s σ y = α.x := by simp [nx, e]
        by_cases hz : I.ZU P α.x
        · exact ⟨y, α, e, hz, h, hr⟩
        have hc := L.next_cases hP hs y hA
        rw [ex] at hc go
        rcases hc with h' | h' | h'
        · exact go (Or.inr ⟨h', hz⟩)
        · exact go (Or.inl ⟨hS _ h', Or.inl h'⟩)
        · have hj := (I.arc_inU P hP y (I.host_of P y (L.host y α e)) α (L.arc y α e) h').1
          refine go (Or.inl ⟨L.land y α e hj, Or.inr ?_⟩)
          exact (h.resolve_left fun h => sx y α e h hj).tail ⟨α, e, rfl, hj⟩
      · have ex : nx s σ y = s y := by
          cases e : σ y with
          | none => simp [nx, e]
          | some α => exact absurd hf (L.not_frozen y α e)
        rcases L.next_cases hP hs y hA with h' | h' | h'
        · refine go (Or.inr ⟨h', fun hz' => ?_⟩)
          obtain ⟨α, e, _⟩ := into_zt hs y hA hz'.1
          exact L.not_frozen y α e hf
        · exact go (Or.inl ⟨hS _ h', Or.inl h'⟩)
        · exact absurd (I.frozen_into_U P hP.toRegular s hs y hf (ex ▸ h')) hz
  exact main v .refl (Or.inl ⟨hv, Or.inr .refl⟩)

/-- the edges of two loaded agents that are not released are disjoint -/
theorem Load.apart (L : I.Load P σ R) (hP : I.Maximal P) (m y : A) (α β : Arc A G) (hne : m ≠ y) (hm : m ∉ R) (hy : y ∉ R) (e : σ m = some α)
    (e' : σ y = some β) : Disjoint α.T β.T := by
  have h1 := I.host_of P m (L.host m α e)
  have h2 := I.host_of P y (L.host y β e')
  have a1 := I.arc_sub P hP m h1 α (L.arc m α e)
  have a2 := I.arc_sub P hP y h2 β (L.arc y β e')
  refine disjoint_of_subset_left a1.1 (disjoint_of_subset_right a2.1 ?_)
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  exact ⟨⟨I.zone_disj P hP m y (I.not_child P m (L.host m α e)) (I.not_child P y (L.host y β e')) hne, disjoint_of_subset_right a2.2 (I.zone_disj_J P m)⟩,
    (disjoint_of_subset_right a1.2 (I.zone_disj_J P y)).symm, L.cost m y α β hne hm hy e e'⟩

/-- **an agent on the first leg can be released**: if the exit of `m` is `z = z_t` with `U_t ≠ ∅` and no released agent is on the walk from `z`,
then `b_z` is not in the cost of the arc of `m` -/
theorem Load.b_notin (L : I.Load P σ R) (ac : I.Acyc P s σ) (com : I.Coms P C σ R) (hO : I.Optimal P C) (hs : I.Succ P s)
    (hS : ∀ m, I.InS P m ∨ I.Soft P m → σ m ≠ none) (m : A) (α : Arc A G) (e : σ m = some α) (hz : I.ZU P α.x) (hm : m ∉ R) (hC : C m = none)
    (hno : ∀ l ∈ R, ¬ I.Reach P s σ α.x l) : I.b α.x ∉ α.D := by
  intro hb
  have hP := hO.maximal
  have hh := I.host_of P m (L.host m α e)
  have ha := L.arc m α e
  have hsub := I.arc_sub P hP m hh α ha
  obtain ⟨_, k, hk, hkT⟩ := I.arc_zu P hP m hh α ha hz.1
  have hsm : ∃ k ∈ I.K α.x, k ∈ J P ∨ ∃ i, k ∈ P i ∧ (P i).card ≤ 2 := ⟨k, hk, by
    rcases mem_union.1 (hsub.1 hkT) with h | h
    exacts [Or.inr (I.zone_small P m hh k h), Or.inl (hsub.2 h)]⟩
  have hsz := (hz.succ hs).1
  by_cases h0 : σ (s α.x) = none
  · -- the successor of `z` is lazy and not loaded
    have hl : I.Lazy P (s α.x) := hsz.resolve_left fun h => hS _ (Or.inr h) h0
    have hCn : C (s α.x) = none := by
      by_contra h
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 h
      rw [(com _ x hx).1] at h0; cases h0
    refine I.lazy_node P C hO s hs α.x hz hl hCn (hsub.2 hb) hsm fun u x hu => ?_
    have hne : m ≠ u := fun h => by rw [← h, hC] at hu; cases hu
    obtain ⟨e', hu'⟩ := com u x hu
    exact ⟨fun h => disjoint_left.1 (L.cost m u _ _ hne hm hu' e e') hb h, fun h => disjoint_left.1 (L.apart hP m u _ _ hne hm hu' e e') hkT (h hk)⟩
  · have hA : I.Act P σ α.x := Or.inr hz.frozen
    have hmw : m ∉ I.walk P s σ α.x := fun h => ac m (Relation.TransGen.head' (.load m α e) ((I.mem_walk ..).1 h).1)
    have r := L.open ac hP hs α.x hA {I.b α.x} (singleton_subset_iff.2 (hsub.2 hb)) (fun y hy => ?_) (Or.inr ⟨hz, rfl, hsm⟩) fun _ y hy hss => ?_
    · obtain ⟨c', h1, h2, h3⟩ := L.end ac hP hs (fun m h => hS m (Or.inl h)) α.x hA
      have hzn : nx s σ α.x = s α.x := by
        cases e' : σ α.x with
        | none => simp [nx, e']
        | some β => exact absurd hz.frozen (L.not_frozen _ β e')
      rcases L.walk_back _ _ h1 with h | ⟨c, hc, hcn⟩
      · exact (I.inU_facts P _ h2).2.1 (h ▸ hz.frozen)
      have hcA := ((I.mem_walk ..).1 hc).2
      have hcf : I.Frozen P c := by
        refine hcA.resolve_left fun h => ?_
        obtain ⟨β, e'⟩ := Option.ne_none_iff_exists'.1 h
        have ex : nx s σ c = β.x := by simp [nx, e']
        rw [← hcn, ex] at h2 h3
        have := (I.arc_inU P hP c (I.host_of P c (L.host c β e')) β (L.arc c β e') h2).1
        exact L.land c β e' this h3
      have hcz : I.ZU P c := by
        refine I.frozen_into_U P hP.toRegular s hs c hcf ?_
        have : nx s σ c = s c := by
          cases e' : σ c with
          | none => simp [nx, e']
          | some β => exact absurd hcf (L.not_frozen _ β e')
        rw [← this, hcn]; exact h2
      rcases L.walk_back _ _ ((I.mem_walk ..).1 hc).1 with h | ⟨y, hy, hyc⟩
      · rw [h, hzn] at hcn; exact h0 (hcn ▸ h3)
      have hy' := (I.mem_walk ..).1 hy
      obtain ⟨β, e', hx⟩ := into_zt hs y hy'.2 (hyc.symm ▸ hcz.1)
      have hyR : y ∉ R := fun h => hno y h hy'.1
      have ht := I.arc_two P hP y (I.host_of P y (L.host y β e')) β (L.arc y β e')
      have eB : I.gB P σ R y = β.T := by simp [gB, e', hyR]
      refine r.no_hard hP hs y hy ?_ (by rw [eB]; exact ht.2)
      rw [eB, ← hx]
      exact ⟨ht.1, fun h => h.1.2.1 (by rw [hx, hyc]; exact hcf)⟩
    · unfold gD
      cases e' : σ y with
      | none => exact disjoint_empty_right _
      | some β =>
        dsimp only
        split_ifs with h
        · exact disjoint_empty_right _
        · exact disjoint_singleton_left.2 (disjoint_left.1 (L.cost m y α β (fun h => hmw (h ▸ hy)) hm h e e') hb)
    · have hc := card_lt_card hss
      rw [I.K_card _ hz.1.1.1] at hc
      obtain ⟨h1, β, e', hB⟩ := I.gB_big hc.le ((I.mem_walk ..).1 hy).2
      rw [hB] at hss
      exact disjoint_left.1 (L.apart hP m y α β (fun h => hmw (h ▸ hy)) hm h1 e e') hkT (hss.1 hk)
end

end Core
end EFX.K4
