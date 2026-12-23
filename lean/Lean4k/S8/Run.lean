import Lean4k.S8.Flow
import Lean4k.Helpers.w04.FirstMover
import Lean4k.S7.L7_8
import Lean4k.S5.L5_3
/-! # Exchanges along arcs (ALGO_TARGET4 3.1, 4.1, 7.1) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the walk from `w ∈ H` stays in `H` until it reaches some `z_t` with `U_t ≠ ∅` -/
def HZ (P : State A G) (nx : A → A) (w : A) : Prop :=
  I.InH P w ∧ ∃ z, I.ZU P z ∧ Relation.ReflTransGen (fun x y => I.InH P x ∧ y = nx x) w z

/-- one step of an exchange: `y` hands `B` to `n` and uses the goods `D` of `J` -/
inductive One (P : State A G) (nx : A → A) (y n : A) (B D : Finset G) : Prop
  /-- a frozen agent, or a member of `H`, gives its base away -/
  | base : I.Frozen P y ∨ I.InH P y → n = nx y → B = P y → D = ∅ → One P nx y n B D
  /-- an option in full -/
  | opt (α : Arc A G) : I.InS P y ∨ I.InU P y → I.IsOption P y α → n = α.x → B = α.T → D = α.D → One P nx y n B D
  | land (α : Arc A G) : I.InU P y → I.IsLanding P y α → n = α.x → B = α.T → D = α.D → One P nx y n B D
  /-- cheaply: `z_t` gets only `b` -/
  | cheap (α : Arc A G) : I.InS P y ∨ I.InU P y → I.IsOption P y α → I.ZU P α.x → I.b α.x ∉ J P → n = α.x → B = {I.b α.x} → D = ∅ → One P nx y n B D
  /-- `z` gets `K_z ⊂ T` instead of the exit of the option -/
  | sub (α : Arc A G) : I.InU P y → I.IsOption P y α → α.path = [] → I.ZU P n → I.K n ⊂ α.T → B = I.K n → D = I.K n ∩ J P → One P nx y n B D
  /-- an exit in `H` from which the walk reaches some `z_t` gets only its top -/
  | top (α : Arc A G) : I.InS P y ∨ I.InU P y → I.IsOption P y α → I.HZ P nx α.x → ¬ I.Locked α.x → I.a α.x ∈ I.zone P y → n = α.x → B = {I.a α.x} → D = ∅ → One P nx y n B D

/-! ### One step -/

theorem ZU.low {P : State A G} {z : A} (h : I.ZU P z) : I.LowT P (I.a z) := by
  obtain ⟨_, u, hu, e⟩ := h; exact ⟨u, (I.inU_facts P u hu).2.2.1, e⟩

/-- an option hands out at least two goods -/
theorem opt_card (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsOption P y α) : 2 ≤ α.T.card := by
  obtain ⟨o, ho, _, _, hT, hh⟩ := I.option_host P hP y hy α h
  by_contra hc
  have h0 := card_pos.2 (I.edge_nonempty _ _ _ hh.1)
  obtain ⟨g, hg⟩ := card_eq_one.1 (by omega : α.T.card = 1)
  exact I.not_needed P hP.valid o ho g (hT (by rw [hg]; exact mem_singleton_self g)) ⟨_, hg ▸ hh.1⟩

theorem One.nq {P : State A G} (hP : I.Max2 P) {nx : A → A} {y n : A} {B D : Finset G} (h : I.One P nx y n B D) : ¬ I.InQ0 P y := by
  rcases h with ⟨h | h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
  · exact fun hq => (I.lemma4_4a P hP y hq.1).1 h
  · exact fun hq => hq.2 h
  · exact I.host_not_Q0 P y h
  · exact I.host_not_Q0 P y (Or.inr h)
  · exact I.host_not_Q0 P y h
  · exact I.host_not_Q0 P y (Or.inr h)
  · exact I.host_not_Q0 P y h

/-- a frozen agent gives its base to its successor -/
theorem One.frozen {P : State A G} {nx : A → A} {y n : A} {B D : Finset G} (h : I.One P nx y n B D) (hf : I.Frozen P y) : n = nx y ∧ B = P y := by
  have hS : ¬ (I.InS P y ∨ I.InU P y) := by rintro (h | h); exacts [h.1 hf, (I.inU_facts P y h).2.1 hf]
  rcases h with ⟨_, h1, h2, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
  exacts [⟨h1, h2⟩, absurd h hS, absurd (Or.inr h) hS, absurd h hS, absurd (Or.inr h) hS, absurd h hS]

/-- the edge of a cheap step -/
theorem cheap_facts (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsOption P y α) (hz : I.ZU P α.x) :
    (I.b α.x ∉ J P → I.b α.x ∈ I.zone P y) ∧ I.KOk P α.x := by
  obtain ⟨o, _, hd, _, hT, hh⟩ := I.option_host P hP y hy α h
  have hE := hh.1
  rw [hz.1.2] at hE
  obtain ⟨hb, k, hk⟩ := I.edge_mild_a _ _ hz.1.1 hE (I.opt_card P hP y hy α h)
  have hk := mem_inter.1 hk
  refine ⟨fun hJ => (I.mem_zone P y _).2 ⟨o, hd, (mem_union.1 (hT hb)).resolve_right hJ⟩, k, hk.2, ?_⟩
  rcases mem_union.1 (hT hk.1) with h' | h'
  · refine Or.inr ⟨o, h', ?_⟩
    rcases Frame.desc_cases hd with rfl | hq
    · exact (I.host_card P o (hy.imp id Or.inr)).2
    · exact (I.inQ_card P o hq.1).le
  · exact Or.inl h'

/-- every step can be carried out -/
theorem One.deliver {P : State A G} (hP : I.Max2 P) {nx : A → A} {y n : A} {B D : Finset G} (h : I.One P nx y n B D) :
    ∃ f, I.Deliver P y f B D ∧ I.FM P f ∧ (3 ≤ B.card → (I.InS P y ∨ I.InU P y) ∧ I.Claim P (I.cend P y) n B ∧
      (I.cend P y ≠ y → f (I.cend P y) = some (I.E P (I.cend P y)))) := by
  have K2 : ∀ x, 3 ≤ (I.K x).card → False := fun x h => by have := card_le_two (a := I.c x) (b := I.d x); unfold K at h; omega
  rcases h with ⟨h, _, rfl, rfl⟩ | ⟨α, h, ho, rfl, rfl, rfl⟩ | ⟨α, h, hl, rfl, rfl, rfl⟩ | ⟨α, h, ho, hz, hb, rfl, rfl, rfl⟩ |
    ⟨α, h, ho, hp, hz, hK, rfl, rfl⟩ | ⟨α, h, ho, hw, hL, ha, rfl, rfl, rfl⟩
  · refine ⟨_, I.deliver_nil P hP y, by simp [FM], fun h3 => ?_⟩
    rcases h with ⟨g, hg, _⟩ | h
    · rw [hg] at h3; simp at h3
    · have := I.inQ_card P y (I.inH_InQ P y h); omega
  · obtain ⟨f, h1, h2, h3⟩ := I.deliver_option' P hP y h α ho
    refine ⟨f, h1, h3, fun hc => ?_⟩
    rcases ho.2.2 with ⟨hp, hcl⟩ | ⟨q, _, _, _, _, h', _, g, _, hT⟩
    · exact ⟨h, hcl, h2 hp⟩
    · have := card_le_two (a := h') (b := g); rw [hT] at hc; omega
  · obtain ⟨f, h1, h2⟩ := I.deliver_landing' P hP y (Or.inr h) α hl
    exact ⟨f, h1, h2, fun hc => (K2 α.x (by rw [← hl.2.2.1]; exact hc)).elim⟩
  · obtain ⟨f, h1, h2⟩ := I.deliver_good' P hP y h _ ((I.cheap_facts P hP y h α ho hz).1 hb)
    exact ⟨f, h1, h2, fun hc => by simp at hc⟩
  · obtain ⟨f, h1, _, h2⟩ := I.deliver_cend' P hP y (Or.inr h)
    refine ⟨f, I.deliver_cost P y f _ _ _ h1 inter_subset_right fun g hg => ?_, h2, fun hc => (K2 n hc).elim⟩
    rcases ho.2.2 with ⟨_, hcl⟩ | ⟨q, hq, _⟩
    · rcases mem_union.1 (hcl.2.2.1 (hK.1 hg)) with h' | h'
      · exact mem_union_left _ h'
      · exact mem_union_right _ (mem_inter.2 ⟨hg, h'⟩)
    · rw [hp] at hq; simp at hq
  · obtain ⟨f, h1, h2⟩ := I.deliver_good' P hP y h _ ha
    exact ⟨f, h1, h2, fun hc => by simp at hc⟩

/-- what the next agent gets -/
theorem One.gets {P : State A G} (hP : I.Max2 P) {C : A → Option A} (F : I.Frame P C) {y n : A} {B D : Finset G} (h : I.One P F.nx y n B D) :
    ¬ I.InQ0 P n ∧ I.Gets P n B := by
  have hZ : ∀ z, I.ZU P z → ¬ I.InQ0 P z := fun z hz hq => (I.zt_facts' P z hz.1).2.1 hq.1
  rcases h with ⟨h | h, rfl, rfl, rfl⟩ | ⟨α, h, ho, rfl, rfl, rfl⟩ | ⟨α, h, hl, rfl, rfl, rfl⟩ | ⟨α, h, ho, hz, hb, rfl, rfl, rfl⟩ |
    ⟨α, h, ho, hp, hz, hK, rfl, rfl⟩ | ⟨α, h, ho, hw, hL, ha, rfl, rfl, rfl⟩
  · obtain ⟨g, hg, hn⟩ := h
    have hE := (F.frz y g hg hn).1
    refine ⟨fun hq => (I.lemma4_4a P hP _ hq.1).2.1 g hE, .edge ?_⟩
    rw [hg]
    exact ⟨hE, fun h' => I.K_ne_single _ h'.1.1.1 g h'.2.symm⟩
  · rcases F.hh y h with ⟨h1, h2⟩ | ⟨h1, h2, _⟩
    · exact ⟨fun hq => h1 hq.1, .edge h2⟩
    · have hq := I.inH_InQ P _ h1
      exact ⟨fun hq => hq.2 h1, .edge ⟨(I.tab_edge _ _ _ hq).2 h2, fun h' => I.inU_not_Q P _ (Or.inl h'.1) hq⟩⟩
  · exact ⟨ho.1, .edge (I.exits P hP y h α ho).1⟩
  · exact ⟨fun hq => I.inU_not_Q P _ (Or.inl hl.1) hq.1, .soft hl.1 hl.2.2.1⟩
  · exact ⟨hZ _ hz, .fall hz.1 (hz.low I) rfl (I.cheap_facts P hP y h α ho hz).2⟩
  · exact ⟨hZ _ hz, .fallK hz.1 (hz.low I) rfl⟩
  · exact ⟨fun hq => hq.2 hw.1, .top hw.1 hL rfl⟩

/-- only an agent `z_t` with `U_t ≠ ∅` gets only its second good -/
theorem One.zu {P : State A G} (hP : I.Max2 P) {C : A → Option A} (F : I.Frame P C) {y n : A} {D : Finset G} (h : I.One P F.nx y n {I.b n} D)
    (hz : I.Zt P n) : I.ZU P n := by
  have hE : ¬ I.IsEdge n (P n) {I.b n} := by rw [hz.2]; exact I.no_need_a n _
  rcases h with ⟨h | h, h1, h2, _⟩ | ⟨α, h, ho, rfl, h2, _⟩ | ⟨α, h, hl, rfl, h2, _⟩ | ⟨α, h, ho, hz', hb, rfl, _⟩ | ⟨α, h, ho, hp, hz', _⟩ | ⟨α, h, ho, hw, hL, ha, rfl, h2, _⟩
  · obtain ⟨g, hg, hn⟩ := h
    have := (F.frz y g hg hn).1
    rw [← hg, ← h2, ← h1] at this; exact absurd this hE
  · have := I.inQ_card P y (I.inH_InQ P y h); rw [← h2] at this; simp at this
  · exact absurd (h2 ▸ (I.exits P hP y h α ho).1.1) hE
  · exact absurd (hl.2.2.1.symm.trans h2.symm) (I.K_ne_single _ hl.1.1.1 _)
  · exact hz'
  · exact hz'
  · exact absurd (I.inH_InQ P _ hw.1) (I.zt_facts' P _ hz).2.1

/-- a member of `H` gets only its top in a `top` step -/
theorem One.top_inv {P : State A G} (hP : I.Max2 P) {C : A → Option A} (F : I.Frame P C) {y n : A} {D : Finset G} (h : I.One P F.nx y n {I.a n} D)
    (hH : I.InH P n) : I.HZ P F.nx n := by
  have hq := I.inH_InQ P n hH
  have hE := (I.lemma4_4a P hP n hq).2.1 (I.a n)
  rcases h with ⟨h | h, h1, h2, _⟩ | ⟨α, h, ho, rfl, h2, _⟩ | ⟨α, h, hl, rfl, h2, _⟩ | ⟨α, h, ho, hz, hb, rfl, _⟩ | ⟨α, h, ho, hp, hz, _⟩ |
    ⟨α, h, ho, hw, hL, ha, rfl, _⟩
  · obtain ⟨g, hg, hn⟩ := h
    have := (F.frz y g hg hn).1
    rw [← hg, ← h2, ← h1] at this; exact absurd this hE
  · have := I.inQ_card P y (I.inH_InQ P y h); rw [← h2] at this; simp at this
  · exact absurd (h2 ▸ (I.exits P hP y h α ho).1.1) hE
  · exact absurd hq (I.inU_not_Q P _ (Or.inl hl.1))
  · exact absurd hq (I.zt_facts' P _ hz.1).2.1
  · exact absurd hq (I.zt_facts' P _ hz.1).2.1
  · exact hw

/-- a hard edge raises `φ`, except for a frozen agent at `{b}` -/
theorem hard_rise (P : State A G) (hP : I.Max2 P) (m : A) (B : Finset G) (h : I.Hard P m B)
    (hb : I.Mild m → P m = {I.b m} → B = I.K m → ¬ I.Frozen P m) : I.phi m (P m) < I.phi m B :=
  (Frame.phi_edge hP.toTT m B h.1).2 fun hk => h.2 ⟨⟨hk.1, hb hk.1 hk.2.1 hk.2.2, hk.2.1⟩, hk.2.2⟩

/-- if `z = z_t` falls in a flow, then `low_t ≠ ∅` -/
theorem fall_low (P : State A G) (X : Flow A G) (hX : X.Ok I P) (z : A) (hz : X.Fall I P z) : I.LowT P (I.a z) := by
  obtain ⟨hz, hr⟩ := hz
  have key : ∀ B, I.Gets P z B → (B = {I.b z} ∨ B = I.K z) → I.LowT P (I.a z) := by
    rintro B (h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, hl, _⟩ | ⟨_, hl, _⟩) hB
    · have hE := h1.1
      rw [hz.2] at hE
      rcases hB with rfl | rfl
      · exact absurd hE (I.no_need_a z _)
      · have := (I.edge_mild_a z _ hz.1 hE (I.K_card z hz.1.1).ge).1
        simp only [K, mem_insert, mem_singleton] at this
        exact (this.elim (I.ne_bc z) (I.ne_bd z)).elim
    · exact absurd (I.inH_InQ P z h1) (I.zt_facts' P z hz).2.1
    · exact absurd (Or.inl h1) (I.zt_facts' P z hz).1
    · exact hl
    · exact hl
  rcases hr with hr | hr
  · exact key _ (hX.gets _ _ hr).2.1 (Or.inl rfl)
  · exact key _ (hX.gets _ _ hr).2.1 (Or.inr rfl)

/-- An exchange along arcs: every `y ∈ W` hands `gv y` to `tg y`. At most one agent, the member of `St`, starts it by taking `sb` from `J`. If a
target is not in `W`, then its base goes to `J`. -/
structure Run {P : State A G} {C : A → Option A} (F : I.Frame P C) (St : Finset A) (sb : A → Finset G) (W : Finset A) (tg : A → A)
    (gv D : A → Finset G) : Prop where
  st : ∀ z ∈ St, z ∈ W ∧ ((I.Soft P z ∧ sb z = I.K z) ∨ (I.ZU P z ∧ sb z = {I.b z} ∧ I.KOk P z))
  s1 : ∀ z ∈ St, ∀ z' ∈ St, z = z'
  sJ : ∀ z ∈ St, sb z ⊆ J P
  sD : ∀ z ∈ St, ∀ y ∈ W, Disjoint (sb z) (D y)
  DD : ∀ y ∈ W, ∀ y' ∈ W, y ≠ y' → Disjoint (D y) (D y')
  one : ∀ y ∈ W, I.One P F.nx y (tg y) (gv y) (D y)
  inj : ∀ y ∈ W, ∀ y' ∈ W, tg y = tg y' → y = y'
  nst : ∀ y ∈ W, tg y ∉ St
  back : ∀ y ∈ W, y ∈ St ∨ ∃ y' ∈ W, tg y' = y
  frz : ∀ y ∈ W, I.Frozen P (tg y) → tg y ∈ W
  hh : ∀ y ∈ W, I.InH P (tg y) → tg y ∈ W
  /-- (E4) -/
  noK : ∀ z, I.ZU P z → ((z ∈ St ∧ sb z = {I.b z}) ∨ ∃ y ∈ W, tg y = z ∧ gv y = {I.b z}) → ∀ y ∈ W, 3 ≤ (gv y).card → ¬ I.K z ⊂ gv y

section
variable (P : State A G) (hP : I.Max2 P) (C : A → Option A) (F : I.Frame P C) (St : Finset A) (sb : A → Finset G) (W : Finset A) (tg : A → A)
  (gv D : A → Finset G) (h : I.Run F St sb W tg gv D)
include hP h

theorem run_flow : ∃ X : Flow A G, X.Ok I P ∧ X.NoK I P ∧ X.St = St ∧ X.sb = sb ∧ X.W = W ∧ X.tg = tg ∧ X.gv = gv ∧ X.D = D ∧
    ∀ y ∈ W, I.FM P (X.f y) := by
  have hf : ∀ y, ∃ f, y ∈ W → I.Deliver P y f (gv y) (D y) ∧ I.FM P f ∧ (3 ≤ (gv y).card → (I.InS P y ∨ I.InU P y) ∧
      I.Claim P (I.cend P y) (tg y) (gv y) ∧ (I.cend P y ≠ y → f (I.cend P y) = some (I.E P (I.cend P y)))) := fun y => by
    by_cases hy : y ∈ W
    · obtain ⟨f, hf⟩ := (h.one y hy).deliver I hP; exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => none, fun h => absurd h hy⟩
  choose f hf using hf
  refine ⟨⟨St, sb, W, tg, gv, f, D⟩, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, fun y hy => (hf y hy).2.1⟩
  · refine ⟨h.sJ, fun z hz => ?_, fun z hz z' hz' hne => absurd (h.s1 z hz z' hz') hne, h.sD, h.DD, fun y hy => (hf y hy).1,
      fun y hy => (h.one y hy).nq I hP, h.inj, h.nst, h.back, ?_, fun y hy hfr => ?_, fun y hy => (hf y hy).2.2⟩
    · rcases (h.st z hz).2 with ⟨_, e⟩ | ⟨_, e, _⟩ <;> simp only [e]
      · exact card_le_two
      · simp
    · rintro m B (⟨hm, rfl⟩ | ⟨y, hy, rfl, rfl⟩)
      · obtain ⟨hw, ⟨hs, e⟩ | ⟨hz, e, hk⟩⟩ := h.st m hm
        · exact ⟨fun hq => I.inU_not_Q P _ (Or.inl hs) hq.1, .soft hs e, fun _ => hw⟩
        · exact ⟨fun hq => (I.zt_facts' P m hz.1).2.1 hq.1, .fall hz.1 (hz.low I) e hk, fun _ => hw⟩
      · exact ⟨((h.one y hy).gets I hP F).1, ((h.one y hy).gets I hP F).2, h.frz y hy⟩
    · obtain ⟨h1, h2⟩ := (h.one y hy).frozen I hfr
      refine ⟨h2, fun g hg hl => ?_⟩
      obtain ⟨g', hg', hn⟩ := hfr
      obtain rfl : g = g' := singleton_injective (hg.symm.trans hg')
      show I.Low P (tg y) ∧ I.a (tg y) = g
      rw [h1]; exact (F.frz y g hg hn).2.1 hl
  · intro y hy h3 z hz hr
    refine h.noK z ?_ ?_ y hy h3
    · rcases hr with ⟨hs, _⟩ | ⟨y', hy', e, e'⟩
      · rcases (h.st z hs).2 with ⟨hs, _⟩ | ⟨h', _⟩
        · exact absurd (Or.inl hs) (I.zt_facts' P z hz).1
        · exact h'
      · have h1 := h.one y' hy'
        have e : tg y' = z := e
        have e' : {I.b z} = gv y' := e'
        rw [e, ← e'] at h1
        exact h1.zu I hP F hz
    · rcases hr with ⟨hs, e⟩ | ⟨y', hy', e, e'⟩
      · exact Or.inl ⟨hs, e.symm⟩
      · exact Or.inr ⟨y', hy', e, e'.symm⟩

/-- the top of an agent `z_t` is handed out by `z_t` itself, to a low agent -/
theorem run_top (y : A) (hy : y ∈ W) (z : A) (hz : I.Zt P z) (e : gv y = {I.a z}) : y = z ∧ (I.LowT P (I.a z) → I.Low P (tg y) ∧ I.a (tg y) = I.a z) := by
  have hmem : I.a z ∈ P z := by rw [hz.2]; exact mem_singleton_self _
  have hyz : y = z := by
    obtain ⟨f, hd, _⟩ := (h.one y hy).deliver I hP
    rcases mem_union.1 (hd.wsub (by rw [e]; exact mem_singleton_self _)) with h' | h'
    · obtain ⟨x, hx, hg⟩ := (I.mem_zone P y _).1 h'
      obtain rfl := I.unique_holder P hP.valid.toIsState hg hmem
      rcases Frame.desc_cases hx with e | e
      · exact e.symm
      · exact absurd e.1 (I.zt_facts' P _ hz).2.1
    · exact absurd hmem ((mem_J P _).1 (hd.dJ h') z)
  subst hyz
  refine ⟨rfl, fun hl => ?_⟩
  obtain ⟨u, hu, hua⟩ := id hl
  have hn : I.Needed P (I.a y) := ⟨u, hua ▸ I.need_a u _ hu.2⟩
  rw [((h.one y hy).frozen I ⟨_, hz.2, hn⟩).1]
  exact (F.frz y _ hz.2 hn).2.1 hl

/-- a member of `H` that gets only its top hands its base on, and at the end some `z_t` gets a complete edge while `{t}` goes to a low agent: Φ rises -/
theorem run_top_false (y : A) (hy : y ∈ W) (hH : I.InH P (tg y)) (e : gv y = {I.a (tg y)}) : False := by
  have ho := h.one y hy
  rw [e] at ho
  obtain ⟨_, z, hz, hw⟩ := ho.top_inv I hP F hH
  have noS : ∀ x, I.InH P x → ¬ (I.InS P x ∨ I.InU P x) := fun x hx h' => by
    rcases h' with h' | h'
    · exact I.inS_not_Q P x h' (I.inH_InQ P x hx)
    · exact I.inU_not_Q P x h' (I.inH_InQ P x hx)
  have base : ∀ x ∈ W, I.InH P x → tg x = F.nx x ∧ gv x = P x := fun x hx hxH => by
    rcases h.one x hx with ⟨_, h1, h2, _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩
    exacts [⟨h1, h2⟩, absurd h' (noS x hxH), absurd (Or.inr h') (noS x hxH), absurd h' (noS x hxH), absurd (Or.inr h') (noS x hxH),
      absurd h' (noS x hxH)]
  have hzf : I.Frozen P z := by
    obtain ⟨hz1, u, hu, ha⟩ := id hz
    exact ⟨_, hz1.2, u, ha ▸ I.need_a u _ (I.inU_facts P u hu).2.2.1.2⟩
  -- the walk stays in `W`
  have walk : ∀ x, Relation.ReflTransGen (fun x y => I.InH P x ∧ y = F.nx x) (tg y) x → (I.InH P x ∨ I.Frozen P x) → x ∈ W ∧
      (x = tg y ∨ ∃ p ∈ W, I.InH P p ∧ tg p = x ∧ gv p = P p) := by
    intro x hx
    induction hx with
    | refl => exact fun _ => ⟨h.hh y hy hH, Or.inl rfl⟩
    | @tail p x _ hpx ih =>
      intro hx'
      obtain ⟨hp, rfl⟩ := hpx
      have hpW := (ih (Or.inl hp)).1
      have hb := base p hpW hp
      refine ⟨?_, Or.inr ⟨p, hpW, hp, hb⟩⟩
      rw [← hb.1] at hx' ⊢
      exact hx'.elim (h.hh p hpW) (h.frz p hpW)
  obtain ⟨hzW, hzp⟩ := walk z hw (Or.inr hzf)
  have hzQ := (I.zt_facts' P z hz.1).2.1
  obtain ⟨p, hpW, hpH, hpz, hpg⟩ := hzp.resolve_left fun e' => hzQ (e' ▸ I.inH_InQ P _ hH)
  have hp2 : (gv p).card = 2 := by rw [hpg]; exact I.inQ_card P p (I.inH_InQ P p hpH)
  -- `z` hands its top to a low agent
  obtain ⟨h1, h2⟩ := (h.one z hzW).frozen I hzf
  obtain ⟨hl, ha⟩ : I.Low P (tg z) ∧ I.a (tg z) = I.a z := by
    obtain ⟨g, hg, hn⟩ := hzf
    obtain rfl : g = I.a z := singleton_injective (hg.symm.trans hz.1.2)
    rw [h1]; exact (F.frz z _ hg hn).2.1 (hz.low I)
  have hK : gv p ≠ I.K z := fun hc => by
    rcases (h.one p hpW).gets I hP F |>.2 with h3 | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨_, _, h3, _⟩ | ⟨h3, _⟩ <;> rw [hpz] at h3
    · have hE := h3.1
      rw [hz.1.2] at hE
      have := (I.edge_mild_a z _ hz.1.1 hE hp2.ge).1
      rw [hc] at this
      simp only [K, mem_insert, mem_singleton] at this
      exact this.elim (I.ne_bc z) (I.ne_bd z)
    · exact hzQ (I.inH_InQ P z h3)
    · exact (I.zt_facts' P z hz.1).1 (Or.inl h3)
    · rw [h3] at hp2; simp at hp2
    · -- a member of `H` hands on a hard edge
      have hE : I.IsEdge z (P z) (P p) := by
        have hn := (base p hpW hpH).1.symm.trans hpz
        rcases F.hh p hpH with ⟨_, h4⟩ | ⟨h4, _⟩
        · rw [hn] at h4; exact h4.1
        · rw [hn] at h4; exact absurd (I.inH_InQ P z h4) hzQ
      rw [hz.1.2, ← hpg] at hE
      have := (I.edge_mild_a z _ hz.1.1 hE hp2.ge).1
      rw [hc] at this
      simp only [K, mem_insert, mem_singleton] at this
      exact this.elim (I.ne_bc z) (I.ne_bd z)
  obtain ⟨X, hX, hKX, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := I.run_flow P hP C F St sb W tg gv D h
  refine I.flow_phi P hP X hX hKX (X.tg z) (Or.inr ⟨z, hzW, rfl, by rw [ha, ← hz.1.2]; exact h2.symm⟩) hl fun z' hz' e' => ?_
  have hzz : z' = z := I.unique_holder P hP.valid.toIsState (g := I.a z) (by rw [hz'.1.2, e', ha]; exact mem_singleton_self _)
    (by rw [hz.1.2]; exact mem_singleton_self _)
  subst hzz
  have key : ∀ B, X.Recv z' B → B = X.gv p := by
    rintro B (⟨hs, _⟩ | ⟨y', hy', e1, e2⟩)
    · exact absurd (hpz ▸ hs) (h.nst p hpW)
    · rw [e2, h.inj y' hy' p hpW (e1.trans hpz.symm)]
  rcases hz'.2 with h3 | h3
  · have := key _ h3; rw [← this] at hp2; simp at hp2
  · exact hK (key _ h3).symm

/-- no member of `H` gets only its top -/
theorem run_no_top (m : A) (hm : I.InH P m) : ¬ ((m ∈ St ∧ {I.a m} = sb m) ∨ ∃ y ∈ W, tg y = m ∧ {I.a m} = gv y) := by
  rintro (⟨hs, _⟩ | ⟨y, hy, rfl, e⟩)
  · rcases (h.st m hs).2 with ⟨h', _⟩ | ⟨h', _⟩
    · exact I.inU_not_Q P _ (Or.inl h') (I.inH_InQ P m hm)
    · exact (I.zt_facts' P _ h'.1).2.1 (I.inH_InQ P m hm)
  · exact I.run_top_false P hP C F St sb W tg gv D h y hy hm e.symm

/-- no mild agent frozen at `{b}` takes part: its base would raise the next agent -/
theorem run_nofb (m : A) (hm : m ∈ W) (hf : I.Frozen P m) (hM : I.Mild m) (hb : P m = {I.b m}) : False := by
  obtain ⟨X, hX, hK, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := I.run_flow P hP C F St sb W tg gv D h
  obtain ⟨h1, h2⟩ := (h.one m hm).frozen I hf
  obtain ⟨g, hg, hn⟩ := hf
  have hE := (F.frz m g hg hn).1
  rw [← h1, ← hg, ← h2] at hE
  refine I.flow_strict P hP X hX hK (I.run_no_top P hP C F _ _ _ _ _ _ h) _ _ (Or.inr ⟨m, hm, rfl, rfl⟩)
    ((Frame.phi_edge hP.toTT _ _ hE).2 fun hk => ?_) (Or.inl fun z hz e => ?_)
  · have := hk.2.2; rw [h2, hb] at this; exact I.K_ne_single _ hk.1.1 _ this.symm
  · have hz1 := hz.1
    have e := h2.symm.trans e
    obtain rfl : z = m := I.unique_holder P hP.valid.toIsState (g := I.a z) (by rw [hz1.2]; exact mem_singleton_self _) (by rw [e]; exact mem_singleton_self _)
    exact I.ne_ab z (singleton_injective (e.symm.trans hb))

/-- proof of `run_strict`. The hypothesis that the agent with the option is in S or U is needed: a frozen `y` always has the option `{g} = P y` of its successor. -/
theorem run_strict' (y : A) (hy : y ∈ W) (hs : ((I.InS P y ∨ I.InU P y) ∧ ∃ α, I.IsOption P y α ∧ tg y = α.x ∧ gv y = α.T) ∨ I.InS P (tg y)) :
    False := by
  have hnf := I.run_nofb P hP C F St sb W tg gv D h
  have htop := I.run_top P hP C F St sb W tg gv D h
  obtain ⟨X, hX, hK, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := I.run_flow P hP C F St sb W tg gv D h
  have hr : X.Recv (X.tg y) (X.gv y) := Or.inr ⟨y, hy, rfl, rfl⟩
  have hH := I.run_no_top P hP C F _ _ _ _ _ _ h
  rcases hs with ⟨hyo, α, ho, e1, e2⟩ | hS
  · have hy' := hyo
    have hh := (I.exits P hP y hy' α ho).1
    have hc := I.opt_card P hP y hy' α ho
    rw [← e1, ← e2] at hh
    rw [← e2] at hc
    refine I.flow_strict P hP X hX hK hH _ _ hr (I.hard_rise P hP _ _ hh fun hm hb _ hfr => ?_) (Or.inl fun z _ e => ?_)
    · exact hnf _ (h.frz y hy hfr) hfr hm hb
    · rw [e] at hc; simp at hc
  · have hg := (hX.gets _ _ hr).2.1
    have hh : I.Hard P (X.tg y) (X.gv y) := by
      rcases hg with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, hl, _⟩ | ⟨h1, hl, _⟩
      · exact h1
      · exact absurd (I.inH_InQ P _ h1) (I.inS_not_Q P _ hS)
      · exact absurd h1 hS.2.2.2
      · obtain ⟨u, hu, e⟩ := hl
        exact absurd ⟨_, h1.2, u, e ▸ I.need_a u _ hu.2⟩ hS.1
      · obtain ⟨u, hu, e⟩ := hl
        exact absurd ⟨_, h1.2, u, e ▸ I.need_a u _ hu.2⟩ hS.1
    have hlt := I.hard_rise P hP _ _ hh fun _ _ _ => hS.1
    refine I.flow_strict P hP X hX hK hH _ _ hr hlt ?_
    by_contra hc
    push Not at hc
    obtain ⟨⟨z, hz, e⟩, hle⟩ := hc
    have hl0 : I.LowT P (I.a z) := I.fall_low P X hX z hz
    obtain ⟨rfl, hl⟩ := htop y hy z hz.1 e
    replace hl := hl hl0
    -- the agent of S is low and not at `{b}` or `K`, so it rises by 2
    have h0 := (I.phi_low _ hl.1.1 _ (hP.adm _)).2.1
    have h1 := (I.phi_mild _ hl.1.1).1
    have h2 := (I.low_iff P hP.toTT _ hl.1.1).1 hl.1
    rw [e, ← hl.2, h1] at hle
    rcases h0 (by omega) with e' | e'
    · exact hS.2.2.2 ⟨hl.1.1, hS.1, e'⟩
    · have := hS.2.2.1; rw [e', I.K_card _ hl.1.1.1] at this; omega

/-- an exchange that contains an option in full, or in which an agent of `S` gets something, is an improvement -/
theorem run_strict (y : A) (hy : y ∈ W)
    (hs : ((I.InS P y ∨ I.InU P y) ∧ ∃ α, I.IsOption P y α ∧ tg y = α.x ∧ gv y = α.T) ∨ I.InS P (tg y)) : False :=
  I.run_strict' P hP C F St sb W tg gv D h y hy hs

/-- the other exchanges (without a start) change neither Φ nor Σ, and the commits stay -/
theorem run_even (hC : I.CSys P C) (hst : St = ∅) (hW : ∀ y ∈ W, tg y ∈ W) (hc : ∀ y ∈ W, C y = none) (hD : ∀ y ∈ W, D y ⊆ I.GJ P C)
    (hk : ∀ y ∈ W, I.ZU P (tg y) → gv y = {I.b (tg y)} → ∃ g ∈ I.K (tg y), g ∈ I.GJ P C ∨ (∃ u, I.InU P u ∧ C u = none ∧ g ∈ I.zone P u) ∨
      ∃ r, I.InS P r ∧ g ∈ I.zone P r) :
    ∃ P', I.TT P' ∧ I.Phi P = I.Phi P' ∧ I.Sig P = I.Sig P' ∧ I.CSys P' C ∧ I.Quiet P P' C ∧ (∀ y ∈ W, P' (tg y) = gv y) ∧
      ∀ m, m ∉ W → P' m = P m := by
  have hnf := I.run_nofb P hP C F St sb W tg gv D h
  have htop := I.run_top P hP C F St sb W tg gv D h
  have hstr := I.run_strict' P hP C F St sb W tg gv D h
  obtain ⟨X, hX, hK, rfl, rfl, rfl, rfl, rfl, rfl, hFM⟩ := I.run_flow P hP C F St sb W tg gv D h
  obtain ⟨P', hr⟩ := I.flow_state P hP X hX
  obtain ⟨hTT, hPhi, hSig, hup⟩ := I.flow_even P hP X hX hK (I.run_no_top P hP C F _ _ _ _ _ _ h) P' hr
  have hand : ∀ y ∈ X.W, P' (X.tg y) = X.gv y := fun y hy => hr.recv _ _ (Or.inr ⟨y, hy, rfl, rfl⟩)
  -- whoever rises gets one good
  have one : ∀ m, I.phi m (P m) < I.phi m (P' m) → (P' m).card = 1 := fun m hm => by
    obtain ⟨_, z, _, e⟩ := hup m hm; rw [e]; simp
  -- nobody moves inside the zones
  have still : ∀ y ∈ X.W, ∀ m, X.f y m = none := by
    intro y hy
    by_contra hc
    push Not at hc
    obtain ⟨c, B, h1, h2, h3, h4⟩ := hFM y hy hc
    have hB := hr.inner y hy c B h1
    have hq := h2.1
    have hE : B = I.E P c → False := fun e => by
      have h5 := (Frame.phi_edge hP.toTT c (I.E P c) ((I.tab_edge _ _ _ hq).2 rfl)).2 fun hk => by
        have := I.inQ_card P c hq; rw [hk.2.1] at this; simp at this
      rw [← e, ← hB] at h5
      have := one c h5; rw [hB, e, I.E_card P c hq] at this; omega
    rcases ((hX.del y hy).dom c B h1).2.2 with e | ⟨k, hk, e⟩
    · exact hE e
    · have h5 := (I.lemma4_4b c _ hq k hk).2.2 (h4.resolve_left hE)
      have e' : P' c = {I.topE c (P c), k} := hB.trans e
      rw [← e'] at h5
      have ht : I.tq P c ≠ k := fun e => (mem_sdiff.1 (I.tq_mem P c hq)).2 (e ▸ hk)
      have := one c h5; rw [hB, e, card_pair ht] at this; omega
  have same : ∀ m, (∀ y ∈ X.W, X.tg y ≠ m) → P' m = P m := fun m hm => hr.same m (by
    rintro B (⟨h1, _⟩ | ⟨y, hy, e, _⟩)
    · rw [hst] at h1; simp at h1
    · exact hm y hy e) fun y hy => still y hy m
  have src : ∀ y ∈ X.W, ∀ g ∈ X.gv y, g ∈ X.D y ∨ g ∈ P y := fun y hy g hg => by
    rcases mem_union.1 ((hX.del y hy).wsub hg) with h' | h'
    · obtain ⟨x, _, hx⟩ := (I.mem_zone P y g).1 h'
      by_cases e : x = y
      · exact Or.inr (e ▸ hx)
      · exact absurd hg ((hX.del y hy).fresh x g hx e (still y hy x)).1
    · exact Or.inl h'
  have wne : ∀ y ∈ X.W, P' y ≠ P y := fun y hy => by
    rcases h.back y hy with h1 | ⟨y', hy', e⟩
    · rw [hst] at h1; simp at h1
    · rw [← e, hand y' hy']; exact ((h.one y' hy').gets I hP F).2.ne I
  -- the moves
  have mv : ∀ y ∈ X.W, (I.InU P (X.tg y) ∧ (X.gv y = {I.a (X.tg y)} ∨ X.gv y = I.K (X.tg y))) ∨
      (I.ZU P (X.tg y) ∧ I.InU P y ∧ (X.gv y = {I.b (X.tg y)} ∨ X.gv y = I.K (X.tg y))) := by
    intro y hy
    have hh1 := hand y hy
    have hin := hW y hy
    have hU : I.InS P y ∨ I.InU P y → I.InU P y := fun h' => h'.resolve_left fun hS => by
      rcases h.back y hy with h1 | ⟨y', hy', e⟩
      · rw [hst] at h1; simp at h1
      · exact hstr y' hy' (Or.inr (e ▸ hS))
    have hg := ((h.one y hy).gets I hP F).2
    have hrise : I.Hard P (X.tg y) (X.gv y) → I.phi (X.tg y) (P (X.tg y)) < I.phi (X.tg y) (P' (X.tg y)) := fun hh => by
      rw [hh1]; exact I.hard_rise P hP _ _ hh fun hm hb _ hfr => hnf _ hin hfr hm hb
    have h1y := h.one y hy
    have htf := I.run_top_false P hP C F _ _ _ _ _ _ h y hy
    generalize hn : X.tg y = n at *
    generalize hB : X.gv y = B at *
    rcases h1y with ⟨h', e1, e2, _⟩ | ⟨α, h', ho, e1, e2, _⟩ | ⟨α, h', hl, e1, e2, _⟩ | ⟨α, h', ho, hz, hb, e1, e2, _⟩ | ⟨α, h', ho, hp, hz, _, e2, _⟩ |
      ⟨α, h', ho, hw, _, _, e1, e2, _⟩
    · left
      have hh : I.Hard P n B := by
        rcases h' with ⟨g, hg', hn'⟩ | h'
        · have hE := (F.frz y g hg' hn').1
          rw [e1, e2, hg']; exact ⟨hE, fun h' => I.K_ne_single _ h'.1.1.1 g h'.2.symm⟩
        · rcases F.hh y h' with ⟨_, h2⟩ | ⟨h1, h2, _⟩
          · rw [e1, e2]; exact h2
          · have hq := I.inH_InQ P _ h1
            rw [e1, e2]; exact ⟨(I.tab_edge _ _ _ hq).2 h2, fun h' => I.inU_not_Q P _ (Or.inl h'.1) hq⟩
      have hlt := hrise hh
      obtain ⟨h2, z, hz, h3⟩ := hup n hlt
      have h3 := hh1.symm.trans h3
      obtain ⟨rfl, h4⟩ := htop y hy z hz.1 (hB.trans h3)
      rw [hn] at h4
      obtain ⟨hl, ha⟩ := h4 (I.fall_low P X hX y hz)
      refine ⟨?_, Or.inl (by rw [h3, ha])⟩
      rw [hh1, h3, ← ha, (I.phi_mild n hl.1).1] at h2
      rcases (I.phi_low n hl.1 _ (hP.adm n)).2.1 (by omega) with e | e
      · exact Or.inl ⟨hl.1, fun hf => hnf n hin hf hl.1 e, e⟩
      · exact Or.inr ⟨hl.1, e⟩
    · exact (hstr y hy (Or.inl ⟨h', α, ho, hn.trans e1, hB.trans e2⟩)).elim
    · left; rw [e1, e2]; exact ⟨Or.inl hl.1, Or.inr hl.2.2.1⟩
    · right; rw [e1]; exact ⟨hz, hU h', Or.inl e2⟩
    · right; exact ⟨hz, h', Or.inr e2⟩
    · exact (htf (e1 ▸ hw.1) (by rw [e2, e1])).elim
  have ex : ∀ m, P' m ≠ P m → ∃ y ∈ X.W, X.tg y = m := fun m hm => by
    by_contra hc; push Not at hc; exact hm (same m hc)
  have hJc : I.comGoods P C ⊆ J P := fun g hg => by
    simp only [comGoods, mem_filter, mem_univ, true_and] at hg
    obtain ⟨u, x, hu, hg⟩ := hg
    exact (Frame.commit_facts hP u x (hC.com u x hu)).2.2.1 hg
  have hq : I.Quiet P P' C := by
    refine ⟨fun m hm => ?_, fun u hu => ?_, fun g hg => ?_, fun f hz hm g hg => ?_, fun f hz e => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := ex m hm
      rw [hand y hy]
      rcases mv y hy with ⟨h1, h2⟩ | ⟨h1, _, h2⟩
      · exact Or.inl ⟨h1, h2.imp id Or.inr⟩
      · exact Or.inr ⟨h1, h2⟩
    · by_contra hm
      obtain ⟨y, hy, rfl⟩ := ex u hm
      rw [hc _ (hW y hy)] at hu; cases hu
    · rw [mem_J]
      intro m hm
      by_cases e : P' m = P m
      · exact (mem_J P g).1 (hJc hg) m (e ▸ hm)
      · obtain ⟨y, hy, rfl⟩ := ex m e
        rw [hand y hy] at hm
        rcases src y hy g hm with h' | h'
        · exact (mem_sdiff.1 (hD y hy h')).2 hg
        · exact (mem_J P g).1 (hJc hg) y h'
    · obtain ⟨y, hy, rfl⟩ := ex f hm
      rw [hand y hy] at hg
      rcases mv y hy with ⟨h1, _⟩ | ⟨_, h1, _⟩
      · exact absurd h1 (I.zt_facts' P _ hz.1).1
      · rcases src y hy g hg with h' | h'
        · exact Or.inl ((hX.del y hy).dJ h')
        · exact Or.inr ⟨y, (I.inU_facts P y h1).2.1, h', wne y hy⟩
    · obtain ⟨y, hy, rfl⟩ := ex f (fun e' => I.ne_ab f (singleton_injective (hz.1.2.symm.trans (e'.symm.trans e))))
      exact hk y hy hz ((hand y hy).symm.trans e)
  exact ⟨P', hTT, hPhi, hSig, (hq.csys I hP hTT hC).1, hq, hand, fun m hm => same m fun y hy e => hm (e ▸ hW y hy)⟩
end

end Core
end EFX.K4
