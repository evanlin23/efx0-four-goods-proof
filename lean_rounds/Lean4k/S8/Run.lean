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
    (hH : I.InH P n) : I.HZ P F.nx n ∧ ¬ I.Locked n ∧ I.Loose P (I.a n) := by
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
  · refine ⟨hw, hL, ?_⟩
    obtain ⟨x, hx, hg⟩ := (I.mem_zone P y _).1 ha
    refine Or.inr ⟨x, ?_, hg⟩
    rcases Frame.desc_cases hx with rfl | hx
    · exact h.elim (fun h => h.1) fun h => (I.inU_facts P _ h).2.1
    · exact (I.lemma4_4a P hP x hx.1).1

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

/-- the pair holders of `H` that are reached from an agent that gets only its top, with the agent `z_t` at the end of the walk -/
def Rch (P : State A G) (W : Finset A) (tg : A → A) (gv : A → Finset G) (x : A) : Prop :=
  ∃ y ∈ W, I.InH P (tg y) ∧ gv y = {I.a (tg y)} ∧ Relation.ReflTransGen (fun x y => I.InH P x ∧ y = tg x) (tg y) x

open Classical in
/-- the good that `x` gets in the rerouted exchange -/
noncomputable def tau (P : State A G) (x : A) : G := if I.InH P x then I.tq P x else I.b x

/-- **Rerouting.** If a member of `H` gets only its top, let every member of `H` on the walk from it keep one good of its base, and hand on
only the good that the next agent needs. Then `z_t` falls to `{b}`, nobody else on the walk loses φ, and the first one rises. So Σ rises and Φ does
not fall. (In the release the members of `H` hand on their whole bases, and `z_t` gets a whole edge. Then Φ rises, but Σ may fall.) -/
theorem run_top_false (y : A) (hy : y ∈ W) (hH : I.InH P (tg y)) (e : gv y = {I.a (tg y)}) : False := by
  classical
  have noS : ∀ x, I.InH P x → ¬ (I.InS P x ∨ I.InU P x) := fun x hx h' => by
    rcases h' with h' | h'
    · exact I.inS_not_Q P x h' (I.inH_InQ P x hx)
    · exact I.inU_not_Q P x h' (I.inH_InQ P x hx)
  have base : ∀ x ∈ W, I.InH P x → tg x = F.nx x ∧ gv x = P x := fun x hx hxH => by
    rcases h.one x hx with ⟨_, h1, h2, _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩ | ⟨_, h', _⟩
    exacts [⟨h1, h2⟩, absurd h' (noS x hxH), absurd (Or.inr h') (noS x hxH), absurd h' (noS x hxH), absurd (Or.inr h') (noS x hxH),
      absurd h' (noS x hxH)]
  have zuF : ∀ z, I.ZU P z → I.Frozen P z := fun z hz => by
    obtain ⟨hz1, u, hu, ha⟩ := id hz
    exact ⟨_, hz1.2, u, ha ▸ I.need_a u _ (I.inU_facts P u hu).2.2.1.2⟩
  have zuQ : ∀ z, I.ZU P z → ¬ I.InH P z := fun z hz hh => (I.zt_facts' P z hz.1).2.1 (I.inH_InQ P z hh)
  -- the agents that are reached are in `W`; they are in `H`, or the walk ends
  have good : ∀ x, I.Rch P W tg gv x → x ∈ W ∧ (I.InH P x ∨ I.ZU P x) := by
    rintro x ⟨y, hy, hH, e, hx⟩
    have ho := h.one y hy
    rw [e] at ho
    obtain ⟨⟨_, z, hz, hw⟩, _⟩ := ho.top_inv I hP F hH
    have : x ∈ W ∧ Relation.ReflTransGen (fun x y => I.InH P x ∧ y = F.nx x) x z := by
      induction hx with
      | refl => exact ⟨h.hh y hy hH, hw⟩
      | @tail p x _ hpx ih =>
        obtain ⟨hp, rfl⟩ := hpx
        obtain ⟨hpW, hpz⟩ := ih
        have hb := base p hpW hp
        rcases Relation.ReflTransGen.cases_head hpz with e' | ⟨x', ⟨_, rfl⟩, hr⟩
        · exact absurd hp (e' ▸ zuQ z hz)
        · rw [hb.1]
          refine ⟨?_, hr⟩
          rcases Relation.ReflTransGen.cases_head hr with e' | ⟨_, ⟨h', _⟩, _⟩
          · rw [← hb.1] at e' ⊢; exact h.frz p hpW (e' ▸ zuF z hz)
          · rw [← hb.1] at h' ⊢; exact h.hh p hpW h'
    refine ⟨this.1, ?_⟩
    rcases Relation.ReflTransGen.cases_head this.2 with e' | ⟨_, ⟨h', _⟩, _⟩
    · exact Or.inr (e' ▸ hz)
    · exact Or.inl h'
  have step : ∀ x, I.Rch P W tg gv x → I.InH P x → I.Rch P W tg gv (tg x) := by
    rintro x ⟨y, hy, hH, e, hx⟩ hxH
    exact ⟨y, hy, hH, e, hx.tail ⟨hxH, rfl⟩⟩
  have prev : ∀ x, I.Rch P W tg gv x → (∃ y ∈ W, tg y = x ∧ I.InH P x ∧ gv y = {I.a x} ∧ ¬ I.Locked x ∧ I.Loose P (I.a x)) ∨
      ∃ p, I.Rch P W tg gv p ∧ I.InH P p ∧ tg p = x ∧ gv p = P p := by
    rintro x ⟨y, hy, hH, e, hx⟩
    rcases Relation.ReflTransGen.cases_tail hx with rfl | ⟨p, hp, hpH, rfl⟩
    · have ho := h.one y hy
      rw [e] at ho
      exact Or.inl ⟨y, hy, rfl, hH, e, (ho.top_inv I hP F hH).2⟩
    · have hr : I.Rch P W tg gv p := ⟨y, hy, hH, e, hp⟩
      exact Or.inr ⟨p, hr, hpH, rfl, (base p (good p hr).1 hpH).2⟩
  -- the base of a member of `H` on the walk contains the good `tau` of the next agent, and a good of `K_z` if the next agent is `z = z_t`
  have pass : ∀ p, I.Rch P W tg gv p → I.InH P p → I.tau P (tg p) ∈ P p ∧ (I.ZU P (tg p) → (P p ∩ I.K (tg p)).Nonempty) := by
    intro p hp hpH
    obtain ⟨hpW, _⟩ := good p hp
    have hb := base p hpW hpH
    have hp2 := I.inQ_card P p (I.inH_InQ P p hpH)
    have hn := (good _ (step p hp hpH)).2
    rcases F.hh p hpH with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> rw [← hb.1] at h1 h2
    · have hz := hn.resolve_left fun h' => h1 (I.inH_InQ P _ h')
      have hE := h2.1
      rw [hz.1.2] at hE
      have h3 := I.edge_mild_a _ _ hz.1.1 hE hp2.ge
      refine ⟨?_, fun _ => h3.2⟩
      unfold tau; rw [if_neg (zuQ _ hz)]; exact h3.1
    · refine ⟨?_, fun hz => absurd h1 (zuQ _ hz)⟩
      unfold tau; rw [if_pos h1, h2]; exact I.tq_mem P _ (I.inH_InQ P _ h1)
  have keep : ∀ p, ∃ k, I.Rch P W tg gv p → I.InH P p → k ∈ P p ∧ k ≠ I.tau P (tg p) ∧ P p = {I.tau P (tg p), k} := by
    intro p
    by_cases hc : I.Rch P W tg gv p ∧ I.InH P p
    · obtain ⟨h1, _⟩ := pass p hc.1 hc.2
      have hp2 := I.inQ_card P p (I.inH_InQ P p hc.2)
      obtain ⟨k, hk⟩ := card_eq_one.1 (by rw [card_erase_of_mem h1, hp2] : ((P p).erase (I.tau P (tg p))).card = 1)
      have hk' : k ∈ (P p).erase (I.tau P (tg p)) := by rw [hk]; exact mem_singleton_self k
      exact ⟨k, fun _ _ => ⟨mem_of_mem_erase hk', (mem_erase.1 hk').1, by rw [← hk, insert_erase h1]⟩⟩
    · exact ⟨I.a p, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose k hk using keep
  obtain ⟨X, hX, hKX, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := I.run_flow P hP C F St sb W tg gv D h
  obtain ⟨P', hr⟩ := I.flow_state P hP X hX
  have hst := hr.ex.st
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  have uh' := fun {g : G} {x y : A} (h : g ∈ P' x) (h' : g ∈ P' y) => I.unique_holder P' hst h h'
  have hand : ∀ y ∈ X.W, P' (X.tg y) = X.gv y := fun y hy => hr.recv _ _ (Or.inr ⟨y, hy, rfl, rfl⟩)
  let R := I.Rch P X.W X.tg X.gv
  have tH : ∀ x, I.InH P x → I.tau P x = I.tq P x := fun x hx => if_pos hx
  have tZ : ∀ x, I.ZU P x → I.tau P x = I.b x := fun x hx => if_neg (zuQ x hx)
  have own : ∀ x, R x → I.tau P x ∈ P' x := by
    intro x hx
    rcases prev x hx with ⟨y, hy, rfl, hH, e, hL, _⟩ | ⟨p, hp, hpH, rfl, e⟩
    · rw [hand y hy, e, tH _ hH, show I.tq P (X.tg y) = I.a (X.tg y) from (I.tab_facts _ _ (I.inH_InQ P _ hH)).2.2.2.2.2.2 hL]
      exact mem_singleton_self _
    · rw [hand p (good p hp).1, e]; exact (pass p hp hpH).1
  let Q : State A G := fun x => if R x then (if I.InH P x then {I.tau P x, k x} else {I.tau P x}) else P' x
  have q0 : ∀ x, ¬ R x → Q x = P' x := fun x hx => if_neg hx
  have qH : ∀ x, R x → I.InH P x → Q x = {I.tq P x, k x} := fun x hx hH => by
    show (if R x then (if I.InH P x then {I.tau P x, k x} else {I.tau P x}) else P' x) = _
    rw [if_pos hx, if_pos hH, tH x hH]
  have qZ : ∀ x, R x → I.ZU P x → Q x = {I.b x} := fun x hx hz => by
    show (if R x then (if I.InH P x then {I.tau P x, k x} else {I.tau P x}) else P' x) = _
    rw [if_pos hx, if_neg (zuQ x hz), tZ x hz]
  have qc : ∀ x, R x → (Q x).card ≤ 2 := fun x hx => by
    rcases (good x hx).2 with h' | h'
    · rw [qH x hx h']; exact card_le_two
    · rw [qZ x hx h']; simp
  have lowR : ∀ x, I.Low P x → ¬ R x := fun x hl hx => by
    rcases (good x hx).2 with h' | h'
    · have h1 := I.inH_InQ P x h'
      have h2 := (I.tab_num x _ h1)
      by_cases hL : I.Locked x
      · have h3 := hL.2
        have h4 := I.hbc x
        have h5 := I.nes4 x hL.1
        have hv := hl.2
        rcases h1.2.2 with ⟨h6, _⟩ | ⟨_, h6⟩ | ⟨_, h6, h7⟩ | ⟨_, h6⟩
        · exact h6 hL
        · rw [h6, I.val_pair x (I.ne_bd x)] at hv; omega
        · rw [h6, I.val_pair x (fun e => hL.1 e.symm)] at hv; omega
        · rw [h6, I.val_pair x (I.ne_ad x)] at hv; omega
      · have := h2.2.1 (h2.2.2.2.2.2.2 hL).2; have := hl.2; omega
    · have := h'.1.2; exact I.low_a x _ this hl.2
  -- where the goods come from
  have src : ∀ x g, g ∈ Q x → g ∈ P' x ∨ (R x ∧ I.InH P x ∧ g = k x) := by
    intro x g hg
    by_cases hx : R x
    · rcases (good x hx).2 with h' | h'
      · rw [qH x hx h', mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl
        · exact Or.inl (tH x h' ▸ own x hx)
        · exact Or.inr ⟨hx, h', rfl⟩
      · rw [qZ x hx h', mem_singleton] at hg; subst hg
        exact Or.inl (tZ x h' ▸ own x hx)
    · exact Or.inl (q0 x hx ▸ hg)
  have kP : ∀ x, R x → I.InH P x → k x ∈ P' (X.tg x) := fun x hx hH => by
    rw [hand x (good x hx).1, (base x (good x hx).1 hH).2]; exact (hk x hx hH).1
  -- the good that `x` keeps is not in the new base of the next agent
  have clash : ∀ x x', R x → I.InH P x → k x ∈ P' x' → k x ∈ Q x' → x = x' := by
    intro x x' hx hH h1 h2
    obtain rfl := uh' h1 (kP x hx hH)
    have hx' := step x hx hH
    rcases (good _ hx').2 with h' | h'
    · rw [qH _ hx' h', mem_insert, mem_singleton] at h2
      rcases h2 with h2 | h2
      · exact absurd (h2.trans (tH _ h').symm) (hk x hx hH).2.1
      · have h3 := (hk _ hx' h').1
        rw [← h2] at h3
        exact uh (hk x hx hH).1 h3
    · rw [qZ _ hx' h', mem_singleton] at h2
      exact absurd (h2.trans (tZ _ h').symm) (hk x hx hH).2.1
  have hQst : I.IsState Q := by
    refine ⟨fun x g hg => ?_, fun x x' hne => disjoint_left.2 fun g hg hg' => hne ?_⟩
    · rcases src x g hg with h' | ⟨hx, hH, rfl⟩
      · exact hst.sub x h'
      · exact hP.valid.sub x (hk x hx hH).1
    · rcases src x g hg with h1 | ⟨hx, hH, h1⟩ <;> rcases src x' g hg' with h2 | ⟨hx', hH', h2⟩
      · exact uh' h1 h2
      · subst h2; exact (clash x' x hx' hH' h1 hg).symm
      · subst h1; exact clash x x' hx hH h2 hg'
      · have h3 := (hk x' hx' hH').1
        rw [← h2, h1] at h3
        exact uh (hk x hx hH).1 h3
  have hJ : ∀ g ∈ J Q, g ∈ J P' := by
    intro g hg
    rw [mem_J] at hg ⊢
    intro x hx
    by_cases hR : R x
    swap
    · exact hg x (q0 x hR ▸ hx)
    have ht : g ≠ I.tau P x := fun e => by
      rcases (good x hR).2 with h' | h'
      · exact hg x (by rw [qH x hR h', e, tH x h']; exact mem_insert_self _ _)
      · exact hg x (by rw [qZ x hR h', e, tZ x h']; exact mem_singleton_self _)
    rcases prev x hR with ⟨y, hy, rfl, hH, e, hL, _⟩ | ⟨p, hp, hpH, rfl, e⟩
    · rw [hand y hy, e, mem_singleton] at hx
      exact ht (by rw [hx, tH _ hH]; exact ((I.tab_facts _ _ (I.inH_InQ P _ hH)).2.2.2.2.2.2 hL).symm)
    · rw [hand p (good p hp).1, e, (hk p hp hpH).2.2, mem_insert, mem_singleton] at hx
      rcases hx with hx | hx
      · exact ht hx
      · exact hg p (by rw [qH p hp hpH, hx]; exact mem_insert_of_mem (mem_singleton_self _))
  -- `z_t` falls, and `{t}` goes to a low agent
  have fallz : ∀ z, R z → I.ZU P z → I.Low P (X.tg z) ∧ I.a (X.tg z) = I.a z ∧ Q (X.tg z) = {I.a z} := by
    intro z hz hzu
    have hzW := (good z hz).1
    have hzf := zuF z hzu
    obtain ⟨h1, h2⟩ := (h.one z hzW).frozen I hzf
    obtain ⟨g, hg, hn⟩ := hzf
    obtain rfl : g = I.a z := singleton_injective (hg.symm.trans hzu.1.2)
    have h3 := (F.frz z _ hg hn).2.1 (hzu.low I)
    rw [← h1] at h3
    exact ⟨h3.1, h3.2, by rw [q0 _ (lowR _ h3.1), hand z hzW, h2, hg]⟩
  have topQ : ∀ x, ¬ R x → I.InH P x → P' x ≠ {I.a x} := by
    intro x hR hH e
    have hx2 := I.inQ_card P x (I.inH_InQ P x hH)
    by_cases hx : ∃ B, X.Recv x B
    · obtain ⟨B, hx⟩ := hx
      have hB := (hr.recv x B hx).symm.trans e
      rcases hx with ⟨hs, _⟩ | ⟨y, hy, rfl, e'⟩
      · rcases (h.st x hs).2 with ⟨h', _⟩ | ⟨h', _⟩
        · exact noS x hH (Or.inr (Or.inl h'))
        · exact zuQ x h' hH
      · exact hR ⟨y, hy, hH, e' ▸ hB, Relation.ReflTransGen.refl⟩
    · push Not at hx
      rw [hr.same x hx fun z hz => by
        by_contra hf
        obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 hf
        exact ((Frame.desc_cases ((hX.del z hz).dom x B hB).1).resolve_left ((hX.del z hz).dom x B hB).2.1).2 hH] at e
      rw [e] at hx2; simp at hx2
  have hE : I.Exch P Q := by
    refine ⟨hQst, fun x => ?_, fun g hg => hr.ex.srcJ g (hJ g hg), fun x hne h2 g hg => ?_, fun x hne h3 => ?_, fun z hz hl hne => ?_, fun x hz e => ?_⟩
    · by_cases hx : R x
      · rcases (good x hx).2 with h' | h'
        · exact .pathH (k x) h' (hk x hx h').1 (qH x hx h')
        · obtain ⟨h1, h2, h3⟩ := fallz x hx h'
          exact .fall _ h'.1 (qZ x hx h') h1 h2 h3
      · have e := q0 x hx
        rcases hr.ex.kind x with h1 | h1 | ⟨k', h1, h2, h3⟩ | ⟨h1, _, h3⟩ | ⟨h1, h2⟩ | ⟨m, h1, h2, h3, h4, h5⟩ | ⟨m, h1, h2, h3, h4, h5⟩ | ⟨k', h1, h2, h3⟩
        · exact .same (e.trans h1)
        · exact .edge (e ▸ h1)
        · exact .path k' h1 h2 (e.trans h3)
        · exact absurd h3 (topQ x hx h1)
        · exact .soft h1 (e.trans h2)
        · exact .fall m h1 (e.trans h2) h3 h4 ((q0 m (lowR m h3)).trans h5)
        · exact .fallK m h1 (e.trans h2) h3 h4 ((q0 m (lowR m h3)).trans h5)
        · exact .pathH k' h1 h2 (e.trans h3)
    · by_cases hx : R x
      swap
      · rw [q0 x hx] at hne h2 hg; exact hr.ex.src2 x hne h2 g hg
      have fr : ∀ p, I.InH P p → I.Free P p := fun p hp => (I.lemma4_4a P hP p (I.inH_InQ P p hp)).1
      rcases src x g hg with h' | ⟨_, hH, rfl⟩
      · rcases prev x hx with ⟨y, hy, rfl, hH, e, _, hl⟩ | ⟨p, hp, hpH, rfl, e⟩
        · rw [hand y hy, e, mem_singleton] at h'; rw [h']; exact hl
        · rw [hand p (good p hp).1, e] at h'; exact Or.inr ⟨p, fr p hpH, h'⟩
      · exact Or.inr ⟨x, fr x hH, (hk x hx hH).1⟩
    · have hx : ¬ R x := fun hx => by have := qc x hx; omega
      rw [q0 x hx] at hne h3 ⊢
      obtain ⟨o, h1, h2, h4, h5⟩ := hr.ex.clm x hne h3
      have ho : ¬ R o := fun hR => by
        have : I.InS P o ∨ I.InU P o ∨ I.InQ0 P o := by
          rcases h1 with h1 | ⟨u, hu, rfl⟩
          · exact Or.inl h1
          · rcases I.cend_eq_or P hP u with e | e
            · rw [e]; exact Or.inr (Or.inl hu)
            · exact Or.inr (Or.inr e)
        rcases (good o hR).2 with h' | h'
        · rcases this with h6 | h6 | h6
          exacts [noS o h' (Or.inl h6), noS o h' (Or.inr h6), h6.2 h']
        · rcases this with h6 | h6 | h6
          exacts [h6.1 (zuF o h'), (I.zt_facts' P o h'.1).1 h6, (I.zt_facts' P o h'.1).2.1 h6.1]
      exact ⟨o, h1, h2, by rw [q0 o ho]; exact h4, by rw [q0 o ho]; exact h5⟩
    · by_cases hx : R z
      · have hzu := (good z hx).2.resolve_left fun h' => (I.zt_facts' P z hz).2.1 (I.inH_InQ P z h')
        exact ⟨_, fallz z hx hzu⟩
      · rw [q0 z hx] at hne
        obtain ⟨m, h1, h2, h3⟩ := hr.ex.rs z hz hl hne
        exact ⟨m, h1, h2, (q0 m (lowR m h1)).trans h3⟩
    · by_cases hx : R x
      · have hzu := (good x hx).2.resolve_left fun h' => (I.zt_facts' P x hz).2.1 (I.inH_InQ P x h')
        rcases prev x hx with ⟨_, _, _, hH, _⟩ | ⟨p, hp, hpH, rfl, _⟩
        · exact absurd hH (zuQ x hzu)
        · obtain ⟨g, hg⟩ := (pass p hp hpH).2 hzu
          have hg := mem_inter.1 hg
          exact ⟨g, hg.2, Or.inr ⟨p, hg.1, (I.inQ_card P p (I.inH_InQ P p hpH)).le⟩⟩
      · exact hr.ex.kv x hz (q0 x hx ▸ e)
  have hTT : I.TT Q := I.lemma5_6 P Q hP hE fun x z hne h3 hz hzb hss => by
    have hx : ¬ R x := fun hx => by have := qc x hx; omega
    rw [q0 x hx] at hne h3 hss
    by_cases hR : R z
    · have hzu := (good z hR).2.resolve_left fun h' => (I.zt_facts' P z hz).2.1 (I.inH_InQ P z h')
      rcases prev z hR with ⟨_, _, _, hH, _⟩ | ⟨p, hp, hpH, rfl, e⟩
      · exact zuQ z hzu hH
      · obtain ⟨g, hg⟩ := (pass p hp hpH).2 hzu
        have hg := mem_inter.1 hg
        have h1 : g ∈ P' (X.tg p) := by rw [hand p (good p hp).1, e]; exact hg.1
        exact hx (uh' (hss.1 hg.2) h1 ▸ hR)
    · rw [q0 z hR] at hzb
      exact I.flow_noK P X hX hKX P' hr x z hne h3 hz hzb hss
  have h3 : ∀ x, I.InH P x → Q x ≠ {I.a x} := by
    intro x hH
    by_cases hx : R x
    · intro e'
      rw [qH x hx hH] at e'
      have h1 : I.tq P x ≠ k x := fun e => (mem_sdiff.1 (I.tq_mem P x (I.inH_InQ P x hH))).2 (e ▸ (hk x hx hH).1)
      have := congrArg card e'
      rw [card_pair h1] at this; simp at this
    · rw [q0 x hx]; exact topQ x hx hH
  -- the first member of `H` rises
  have hR : R (X.tg y) := ⟨y, hy, hH, e, Relation.ReflTransGen.refl⟩
  have hL : ¬ I.Locked (X.tg y) := by
    have ho := h.one y hy
    rw [e] at ho
    exact (ho.top_inv I hP F hH).2.1
  have h1 : I.tq P (X.tg y) ≠ k (X.tg y) := fun e => (mem_sdiff.1 (I.tq_mem P _ (I.inH_InQ P _ hH))).2 (e ▸ (hk _ hR hH).1)
  refine hP.max Q hTT ⟨I.Phi_le P Q hP.toTT hE, I.Sig_lt P Q hP.toTT hE h3 (X.tg y) ?_ (Or.inl fun z _ e' => ?_)⟩
  · rw [qH _ hR hH]
    exact (I.lemma4_4b _ _ (I.inH_InQ P _ hH) _ (hk _ hR hH).1).2.2 hL
  · rw [qH _ hR hH] at e'
    have := congrArg card e'
    rw [card_pair h1] at this; simp at this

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
