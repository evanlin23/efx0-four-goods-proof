import Lean4k.Arcs.Commits
/-! # Loading: loadings, walks, and why there are no cycles -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- in a finite set, a chain that no arrow enters, for a relation in which every element has at most one predecessor, stops -/
theorem chain_stop {A : Type} [Finite A] (r : A → A → Prop) (inj : ∀ x x' y, r x y → r x' y → x = x') (p : A) (hp : ∀ x, ¬ r x p) :
    ∃ m, Relation.ReflTransGen r p m ∧ ∀ y, ¬ r m y := by
  have irr : ∀ x, Relation.ReflTransGen r p x → ¬ Relation.TransGen r x x := by
    intro x hx
    induction hx with
    | refl => intro h; obtain ⟨c, _, h⟩ := Relation.TransGen.tail'_iff.1 h; exact hp c h
    | @tail b c _ hbc ih =>
      intro h
      obtain ⟨d, h1, h2⟩ := Relation.TransGen.tail'_iff.1 h
      obtain rfl := inj _ _ _ hbc h2
      exact ih (Relation.TransGen.head' hbc h1)
  let r' : A → A → Prop := fun y x => Relation.ReflTransGen r p x ∧ Relation.TransGen r x y
  have : Std.Irrefl r' := ⟨fun x h => irr x h.1 h.2⟩
  have : IsTrans A r' := ⟨fun _ _ _ h h' => ⟨h'.1, h'.2.trans h.2⟩⟩
  have wf : WellFounded r' := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨m, hm, hmin⟩ := wf.has_min {x | Relation.ReflTransGen r p x} ⟨p, .refl⟩
  exact ⟨m, hm, fun y hy => hmin y (hm.tail hy) ⟨hm, .single hy⟩⟩

/-- two chains that end in the same element and that no arrow enters are equal -/
theorem chain_eq {A : Type} (r : A → A → Prop) (inj : ∀ x x' y, r x y → r x' y → x = x') (p q m : A) (hp : ∀ x, ¬ r x p) (hq : ∀ x, ¬ r x q)
    (h : Relation.ReflTransGen r p m) (h' : Relation.ReflTransGen r q m) : p = q := by
  induction h with
  | refl =>
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨c, _, hc⟩
    exacts [e, absurd hc (hp c)]
  | @tail b c _ hbc ih =>
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨d, h1, h2⟩
    · exact absurd (e ▸ hbc) (hq b)
    · exact ih (inj _ _ _ h2 hbc ▸ h1)

variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- one step of a walk: from a loaded agent to its exit, from a frozen agent to its successor -/
inductive Step (P : State A G) (s : A → A) (σ : A → Option (Arc A G)) : A → A → Prop
  | load (y : A) (α : Arc A G) : σ y = some α → Step P s σ y α.x
  | frz (y : A) : I.Frozen P y → Step P s σ y (s y)

/-- walks -/
def Reach (P : State A G) (s : A → A) (σ : A → Option (Arc A G)) : A → A → Prop := Relation.ReflTransGen (I.Step P s σ)
/-- no walk returns -/
def Acyc (P : State A G) (s : A → A) (σ : A → Option (Arc A G)) : Prop := ∀ y, ¬ Relation.TransGen (I.Step P s σ) y y
/-- active agents: loaded or frozen -/
def Act (P : State A G) (σ : A → Option (Arc A G)) (y : A) : Prop := σ y ≠ none ∨ I.Frozen P y
/-- the loaded agent `y` lands on the soft agent `j` -/
def Land (P : State A G) (σ : A → Option (Arc A G)) (y j : A) : Prop := ∃ α, σ y = some α ∧ α.x = j ∧ I.Soft P j

/-- A **loading**: some agents of `S ∪ U` are loaded with arcs, and the agents in `R` are released. The costs of the agents that are not released are
disjoint. -/
structure Load (P : State A G) (σ : A → Option (Arc A G)) (R : Finset A) : Prop where
  host : ∀ m α, σ m = some α → I.InS P m ∨ I.InU P m
  arc : ∀ m α, σ m = some α → I.IsArc P m α
  meet : ∀ m α, σ m = some α → ∃ g ∈ α.T, g ∈ I.zone P m
  land : ∀ m α, σ m = some α → I.Soft P α.x → σ α.x ≠ none
  cost : ∀ m m' α α', m ≠ m' → m ∉ R → m' ∉ R → σ m = some α → σ m' = some α' → Disjoint α.D α'.D
  rel : ∀ m ∈ R, ∃ α, σ m = some α ∧ I.ZU P α.x ∧ I.b α.x ∉ α.D ∧
    (I.InS P m ∨ ∃ w, I.Lazy P w ∧ σ w ≠ none ∧ Relation.ReflTransGen (I.Land P σ) w m)
  noK : ∀ l m α β, l ∈ R → m ∉ R → σ l = some α → σ m = some β → ¬ I.K α.x ⊂ β.T

/-- the next agent on a walk -/
def nx (s : A → A) (σ : A → Option (Arc A G)) (y : A) : A := match σ y with | some α => α.x | none => s y
/-- what an active agent gives in a run -/
def gB (P : State A G) (σ : A → Option (Arc A G)) (R : Finset A) (y : A) : Finset G :=
  match σ y with | some α => if y ∈ R then {I.b α.x} else α.T | none => P y
/-- which goods of `J` it uses -/
def gD (σ : A → Option (Arc A G)) (R : Finset A) (y : A) : Finset G := match σ y with | some α => if y ∈ R then ∅ else α.D | none => ∅
open Classical in
/-- the active agents on the walk from `p` -/
noncomputable def walk (P : State A G) (s : A → A) (σ : A → Option (Arc A G)) (p : A) : Finset A := univ.filter fun y => I.Reach P s σ p y ∧ I.Act P σ y

theorem mem_walk (P : State A G) (s : A → A) (σ : A → Option (Arc A G)) (p y : A) : y ∈ I.walk P s σ p ↔ I.Reach P s σ p y ∧ I.Act P σ y := by
  simp [walk]

/-- an arc that ends in `U` lands: its exit is a soft agent `j` and its edge is `K_j` -/
theorem arc_inU (P : State A G) (hP : I.Maximal P) (m : A) (hm : I.Host P m) (α : Arc A G) (h : I.IsArc P m α) (hU : I.InU P α.x) :
    I.Soft P α.x ∧ α.T = I.K α.x := by
  obtain ⟨h1, h2⟩ := I.arc_two P hP m hm α h; exact I.inU_edge P _ hU _ h1 h2

section
variable {I} {P : State A G} {s : A → A} {σ : A → Option (Arc A G)} {R : Finset A}

theorem Load.not_frozen (L : I.Load P σ R) (y : A) (α : Arc A G) (h : σ y = some α) : ¬ I.Frozen P y := (I.host_of P y (L.host y α h)).1

theorem Load.step_iff (L : I.Load P σ R) (y x : A) : I.Step P s σ y x ↔ I.Act P σ y ∧ x = nx s σ y := by
  constructor
  · rintro (⟨α, h⟩ | h)
    · exact ⟨Or.inl (by rw [h]; simp), by simp [nx, h]⟩
    · refine ⟨Or.inr h, ?_⟩
      cases e : σ y with
      | none => simp [nx, e]
      | some α => exact absurd h (L.not_frozen y α e)
  · rintro ⟨h, rfl⟩
    cases e : σ y with
    | none => simp only [nx, e]; exact .frz y (h.resolve_left fun h => h e)
    | some α => simp only [nx, e]; exact .load y α e

theorem Load.unique (L : I.Load P σ R) (y x x' : A) (h : I.Step P s σ y x) (h' : I.Step P s σ y x') : x = x' :=
  ((L.step_iff y x).1 h).2.trans ((L.step_iff y x').1 h').2.symm

theorem Load.gift (L : I.Load P σ R) (y : A) (h : I.Act P σ y) : I.Gift P s y (nx s σ y) (I.gB P σ R y) (gD σ R y) := by
  cases e : σ y with
  | none =>
    simp only [nx, gB, gD, e]; exact .base (h.resolve_left fun h => h e) rfl rfl rfl
  | some α =>
    have hh := I.host_of P y (L.host y α e)
    simp only [nx, gB, gD, e]
    split_ifs with hR
    · obtain ⟨α', e', hz, hb, _⟩ := L.rel y hR
      rw [e] at e'; cases e'
      exact .cheap α.T α.D (L.host y α e) (L.arc y α e) hz hb rfl rfl
    · exact .full (L.host y α e) (L.arc y α e)

theorem Load.costs (L : I.Load P σ R) (y y' : A) (h : y ≠ y') : Disjoint (gD σ R y) (gD σ R y') := by
  unfold gD
  cases e : σ y with
  | none => exact disjoint_empty_left _
  | some α =>
    cases e' : σ y' with
    | none => exact disjoint_empty_right _
    | some α' =>
      dsimp only
      split_ifs with h1 h2 h2
      exacts [disjoint_empty_left _, disjoint_empty_left _, disjoint_empty_right _, L.cost y y' α α' h h1 h2 e e']

/-- if `x = z_t` gets only `b_x`, then the giver is released -/
theorem Load.cheap_iff (L : I.Load P σ R) (hP : I.Maximal P) (hs : I.Succ P s) (y : A) (h : I.Act P σ y) (hz : I.Zt P (nx s σ y))
    (hB : I.gB P σ R y = {I.b (nx s σ y)}) : y ∈ R ∧ ∃ α, σ y = some α ∧ α.x = nx s σ y := by
  cases e : σ y with
  | none =>
    exfalso
    have hf := h.resolve_left fun h => h e
    simp only [nx, gB, e] at hz hB
    obtain ⟨g, hg, hn⟩ := hf
    have := (hs y g hg hn).1
    rw [← hg, hB, hz.2] at this; exact I.no_need_a _ _ this
  | some α =>
    refine ⟨?_, α, rfl, by simp [nx, e]⟩
    by_contra hR
    simp only [nx, gB, e, if_neg hR] at hz hB
    have := (I.arc_two P hP y (I.host_of P y (L.host y α e)) α (L.arc y α e)).2
    rw [hB] at this; simp at this

theorem gB_big {y : A} (h : 2 ≤ (I.gB P σ R y).card) (hy : I.Act P σ y) : y ∉ R ∧ ∃ α, σ y = some α ∧ I.gB P σ R y = α.T := by
  cases e : σ y with
  | none =>
    obtain ⟨g, hg, _⟩ := hy.resolve_left fun h => h e
    simp only [gB, e, hg, card_singleton] at h; omega
  | some α =>
    by_cases hR : y ∈ R
    · simp only [gB, e, if_pos hR, card_singleton] at h; omega
    · exact ⟨hR, α, rfl, by simp only [gB, e, if_neg hR]⟩

theorem Load.noK' (L : I.Load P σ R) (hP : I.Maximal P) (hs : I.Succ P s) (f y y' : A) (hf : I.ZU P f) (h : I.Act P σ y) (h' : I.Act P σ y')
    (e : nx s σ y' = f) (hB : I.gB P σ R y' = {I.b f}) : ¬ I.K f ⊂ I.gB P σ R y := by
  subst e
  obtain ⟨hR, α, e, he⟩ := L.cheap_iff hP hs y' h' hf.1 hB
  intro hss
  have hc := card_lt_card hss
  rw [I.K_card _ hf.1.1.1] at hc
  obtain ⟨hy, β, e', hT⟩ := I.gB_big hc.le h
  rw [hT, ← he] at hss
  exact L.noK y' y α β hR hy e e' hss

theorem Load.walk_inj (L : I.Load P σ R) (ac : I.Acyc P s σ) (p y y' : A) (h : y ∈ I.walk P s σ p) (h' : y' ∈ I.walk P s σ p)
    (e : nx s σ y = nx s σ y') : y = y' := by
  rw [mem_walk] at h h'
  have key : ∀ y y', I.Act P σ y → I.Act P σ y' → nx s σ y = nx s σ y' → I.Reach P s σ y y' → y = y' := by
    intro y y' h h' e hr
    rcases Relation.ReflTransGen.cases_head hr with e' | ⟨c, hc, hr'⟩
    · exact e'
    · rw [((L.step_iff y c).1 hc).2, e] at hr'
      exact absurd (Relation.TransGen.head' ((L.step_iff y' _).2 ⟨h', rfl⟩) hr') (ac y')
  rcases Relation.ReflTransGen.total_of_right_unique (r := I.Step P s σ) (fun _ _ _ h h' => L.unique _ _ _ h h') h.1 h'.1 with hr | hr
  · exact key y y' h.2 h'.2 e hr
  · exact (key y' y h'.2 h.2 e.symm hr).symm

/-- every active agent on the walk from `p`, except `p`, is the next one after another active agent on the walk -/
theorem Load.walk_back (L : I.Load P σ R) (p y : A) (h : I.Reach P s σ p y) : y = p ∨ ∃ y' ∈ I.walk P s σ p, nx s σ y' = y := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨c, h1, h2⟩
  · exact Or.inl e
  · have := (L.step_iff c y).1 h2
    exact Or.inr ⟨c, (I.mem_walk ..).2 ⟨h1, this.1⟩, this.2.symm⟩

theorem Load.walk_next (L : I.Load P σ R) (p y : A) (h : y ∈ I.walk P s σ p) : I.Reach P s σ p (nx s σ y) := by
  rw [mem_walk] at h; exact h.1.tail ((L.step_iff y _).2 ⟨h.2, rfl⟩)

theorem Load.walk_ne (L : I.Load P σ R) (ac : I.Acyc P s σ) (p y : A) (h : y ∈ I.walk P s σ p) : nx s σ y ≠ p := fun e => by
  rw [mem_walk] at h
  exact ac p (Relation.TransGen.tail' h.1 ((L.step_iff y p).2 ⟨h.2, e.symm⟩))

/-- **the run that starts at `p`** and follows the walk to its end -/
theorem Load.open (L : I.Load P σ R) (ac : I.Acyc P s σ) (hP : I.Maximal P) (hs : I.Succ P s) (p : A) (hp : I.Act P σ p) (B₀ : Finset G)
    (hJ : B₀ ⊆ J P) (hd : ∀ y ∈ I.walk P s σ p, Disjoint B₀ (gD σ R y))
    (h0 : (I.Soft P p ∧ B₀ = I.K p) ∨ (I.ZU P p ∧ B₀ = {I.b p} ∧ ∃ k ∈ I.K p, k ∈ J P ∨ ∃ i, k ∈ P i ∧ (P i).card ≤ 2))
    (hK : I.ZU P p → ∀ y ∈ I.walk P s σ p, ¬ I.K p ⊂ I.gB P σ R y) :
    I.Run P s (I.walk P s σ p) (nx s σ) (I.gB P σ R) (gD σ R) (some p) B₀ where
  gift := fun y hy => L.gift y ((I.mem_walk ..).1 hy).2
  inj := fun y hy y' hy' e => L.walk_inj ac p y y' hy hy' e
  cost := fun y _ y' _ h => L.costs y y' h
  back := fun y hy => (L.walk_back p y ((I.mem_walk ..).1 hy).1).imp (fun h => by rw [h]) id
  frz := fun y hy hf => (I.mem_walk ..).2 ⟨L.walk_next p y hy, Or.inr hf⟩
  start := fun z hz => by
    cases hz; exact ⟨(I.mem_walk ..).2 ⟨.refl, hp⟩, fun y hy => L.walk_ne ac p y hy, hJ, hd, h0⟩
  noK := fun f hf h y hy => by
    rcases h with ⟨e, _⟩ | ⟨y', hy', e, hB⟩
    · cases e; exact hK hf y hy
    · exact L.noK' hP hs f y y' hf ((I.mem_walk ..).1 hy).2 ((I.mem_walk ..).1 hy').2 e hB

/-- **the run along a cycle** that is closed by a gift of `v` to `p` -/
theorem Load.close (L : I.Load P σ R) (ac : I.Acyc P s σ) (hP : I.Maximal P) (hs : I.Succ P s) (v p : A) (B D : Finset G) (hv : ¬ I.Act P σ v)
    (hpv : I.Reach P s σ p v) (hg : I.Gift P s v p B D) (h2 : 2 ≤ B.card) (hd : ∀ y ∈ I.walk P s σ p, Disjoint D (gD σ R y))
    (hK : ∀ l α, l ∈ R → σ l = some α → I.Reach P s σ p l → ¬ I.K α.x ⊂ B) :
    I.Run P s (insert v (I.walk P s σ p)) (Function.update (nx s σ) v p) (Function.update (I.gB P σ R) v B) (Function.update (gD σ R) v D) none ∅ := by
  have ne : ∀ y ∈ I.walk P s σ p, y ≠ v := fun y hy e => hv (e ▸ ((I.mem_walk ..).1 hy).2)
  refine ⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun y hy y' hy' h => ?_, fun y hy => Or.inr ?_, fun y hy hf => ?_, fun z hz => (by cases hz), fun f hf h y hy => ?_⟩
  · rcases mem_insert.1 hy with rfl | hy
    · simpa using hg
    · simp only [Function.update_of_ne (ne y hy)]; exact L.gift y ((I.mem_walk ..).1 hy).2
  · rcases mem_insert.1 hy with rfl | hy <;> rcases mem_insert.1 hy' with rfl | hy'
    · rfl
    · rw [Function.update_self, Function.update_of_ne (ne y' hy')] at e; exact absurd e.symm (L.walk_ne ac p y' hy')
    · rw [Function.update_self, Function.update_of_ne (ne y ‹_›)] at e; exact absurd e (L.walk_ne ac p y ‹_›)
    · rw [Function.update_of_ne (ne y hy), Function.update_of_ne (ne y' hy')] at e; exact L.walk_inj ac p y y' hy hy' e
  · rcases mem_insert.1 hy with rfl | hy <;> rcases mem_insert.1 hy' with rfl | hy'
    · exact absurd rfl h
    · rw [Function.update_self, Function.update_of_ne (ne y' hy')]; exact hd y' hy'
    · rw [Function.update_self, Function.update_of_ne (ne y ‹_›)]; exact (hd y ‹_›).symm
    · rw [Function.update_of_ne (ne y hy), Function.update_of_ne (ne y' hy')]; exact L.costs y y' h
  · have hr : I.Reach P s σ p y := by
      rcases mem_insert.1 hy with rfl | hy
      exacts [hpv, ((I.mem_walk ..).1 hy).1]
    rcases L.walk_back p y hr with e | ⟨y', hy', e⟩
    · exact ⟨v, mem_insert_self .., by rw [Function.update_self, e]⟩
    · exact ⟨y', mem_insert_of_mem hy', by rw [Function.update_of_ne (ne y' hy')]; exact e⟩
  · refine mem_insert_of_mem ((I.mem_walk ..).2 ⟨?_, Or.inr hf⟩)
    rcases mem_insert.1 hy with rfl | hy
    · rw [Function.update_self]; exact .refl
    · rw [Function.update_of_ne (ne y hy)]; exact L.walk_next p y hy
  · rcases h with ⟨h, _⟩ | ⟨y', hy', e, hB⟩
    · cases h
    rcases mem_insert.1 hy' with rfl | hy'
    · rw [Function.update_self] at hB; rw [hB] at h2; simp at h2
    rw [Function.update_of_ne (ne y' hy')] at e hB
    have hw' := (I.mem_walk ..).1 hy'
    rcases mem_insert.1 hy with rfl | hy
    · rw [Function.update_self]
      subst e
      obtain ⟨h1, α, h3, h4⟩ := L.cheap_iff hP hs y' hw'.2 hf.1 hB
      rw [← h4]; exact hK y' α h1 h3 hw'.1
    · rw [Function.update_of_ne (ne y hy)]
      exact L.noK' hP hs f y y' hf ((I.mem_walk ..).1 hy).2 hw'.2 e hB

/-- an edge `K_j` of a loaded agent that lands is not contained in `J` and not in what another agent of `S ∪ U` can use -/
theorem Load.land_far (L : I.Load P σ R) (hP : I.Maximal P) (y j : A) (h : I.Land P σ y j) : ∃ g ∈ I.K j, g ∈ I.zone P y := by
  obtain ⟨α, e, rfl, hj⟩ := h
  obtain ⟨g, hg, hz⟩ := L.meet y α e
  rw [(I.arc_inU P hP y (I.host_of P y (L.host y α e)) α (L.arc y α e) (Or.inl hj)).2] at hg
  exact ⟨g, hg, hz⟩

theorem Load.land_only (L : I.Load P σ R) (hP : I.Maximal P) (y j v : A) (α : Arc A G) (h : I.Land P σ y j) (hv : I.InS P v ∨ I.InU P v) (ha : I.IsArc P v α)
    (hx : α.x = j) : v = y := by
  obtain ⟨g, hg, hz⟩ := L.land_far hP y j h
  obtain ⟨β, e, _, hj⟩ := h
  subst hx
  have hT := (I.arc_inU P hP v (I.host_of P v hv) α ha (Or.inl hj)).2
  have hsub := I.arc_sub P hP v (I.host_of P v hv) α ha
  by_contra hne
  have hgv : g ∉ I.zone P v := fun h => disjoint_left.1 (I.zone_disj P hP v y (I.not_child P v hv) (I.not_child P y (L.host y β e)) hne) h hz
  have hgJ := hsub.2 ((mem_union.1 (hsub.1 (hT ▸ hg))).resolve_left hgv)
  exact disjoint_left.1 (I.zone_disj_J P y) hz hgJ

theorem Load.land_inj (L : I.Load P σ R) (hP : I.Maximal P) (y y' j : A) (h : I.Land P σ y j) (h' : I.Land P σ y' j) : y = y' := by
  obtain ⟨α, e, hx, _⟩ := id h
  exact L.land_only hP y' j y α h' (L.host y α e) (L.arc y α e) hx

/-- **no run through a soft agent on which nobody lands**: such a run contains an arc with a hard edge that is carried out in full -/
theorem Load.stray (L : I.Load P σ R) (hP : I.Maximal P) (hs : I.Succ P s) (p : A) (hp : I.Soft P p) (hl : σ p ≠ none) (hno : ∀ y, ¬ I.Land P σ y p)
    {W : Finset A} {x : A → A} {B D : A → Finset G} {z₀ : Option A} {B₀ : Finset G} (r : I.Run P s W x B D z₀ B₀)
    (hW : ∀ y ∈ I.walk P s σ p, y ∈ W ∧ x y = nx s σ y ∧ B y = I.gB P σ R y) : False := by
  obtain ⟨m, hm, hend⟩ := chain_stop (I.Land P σ) (L.land_inj hP) p hno
  have hr : I.Reach P s σ p m ∧ σ m ≠ none ∧ I.Soft P m := by
    clear hend
    induction hm with
    | refl => exact ⟨.refl, hl, hp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨α, e, rfl, hj⟩ := hbc
      exact ⟨ih.1.tail (.load b α e), L.land b α e hj, hj⟩
  obtain ⟨α, e⟩ := Option.ne_none_iff_exists'.1 hr.2.1
  have hR : m ∉ R := fun hR => by
    obtain ⟨_, _, _, _, h | ⟨w, hw, _, h⟩⟩ := L.rel m hR
    · exact h.2.2.2 hr.2.2
    · have hw' : ∀ y, ¬ I.Land P σ y w := fun y ⟨_, _, _, h⟩ => I.K_ne_single w hw.1.1 _ (hw.2.symm.trans h.2.2)
      have := chain_eq _ (L.land_inj hP) p w m hno hw' hm h
      subst this; exact I.K_ne_single p hw.1.1 _ (hw.2.symm.trans hp.2.2)
  obtain ⟨h1, h2, h3⟩ := hW m ((I.mem_walk ..).2 ⟨hr.1, Or.inl hr.2.1⟩)
  have hh := I.host_of P m (L.host m α e)
  have ht := I.arc_two P hP m hh α (L.arc m α e)
  have e2 : x m = α.x := by rw [h2]; simp [nx, e]
  have e3 : B m = α.T := by rw [h3]; simp [gB, e, hR]
  exact r.no_hard hP hs m h1 (by rw [e2, e3]; exact ⟨ht.1, fun h => hend _ ⟨α, e, rfl, h.1⟩⟩) (by rw [e3]; exact ht.2)

/-- if `j` is a loaded soft agent, then `K_j` does not lie in the part of `J` outside the costs -/
theorem Load.self (L : I.Load P σ R) (ac : I.Acyc P s σ) (hP : I.Maximal P) (hs : I.Succ P s) (j : A) (hj : I.Soft P j) (hl : σ j ≠ none)
    (hJ : I.K j ⊆ J P) (hd : ∀ m α, m ∉ R → σ m = some α → Disjoint (I.K j) α.D) : False := by
  refine L.stray hP hs j hj hl (fun y h => ?_) (L.open ac hP hs j (Or.inl hl) (I.K j) hJ (fun y _ => ?_) (Or.inl ⟨hj, rfl⟩) fun h => absurd h.frozen hj.2.1)
    fun y hy => ⟨hy, rfl, rfl⟩
  · obtain ⟨g, h1, h2⟩ := L.land_far hP y j h
    exact disjoint_left.1 (I.zone_disj_J P y) h2 (hJ h1)
  · unfold gD
    cases e : σ y with
    | none => exact disjoint_empty_right _
    | some α =>
      dsimp only
      split_ifs with h
      exacts [disjoint_empty_right _, hd y α h e]

/-- walks after loading `v` -/
theorem reach_update (v : A) (α : Arc A G) (a b : A) (h : I.Reach P s (Function.update σ v (some α)) a b) (hv : ¬ I.Frozen P v) :
    I.Reach P s σ a b ∨ (I.Reach P s σ a v ∧ I.Reach P s σ α.x b) := by
  have st : ∀ b c, b ≠ v → I.Step P s (Function.update σ v (some α)) b c → I.Step P s σ b c := by
    rintro b c hb (⟨β, h⟩ | h)
    · rw [Function.update_of_ne hb] at h; exact .load b β h
    · exact .frz b h
  induction h with
  | refl => exact Or.inl .refl
  | @tail b c _ h ih =>
    by_cases e : b = v
    · subst e
      have hc : c = α.x := by
        rcases h with ⟨β, h⟩ | h
        · rw [Function.update_self] at h; cases h; rfl
        · exact absurd h hv
      subst hc; exact Or.inr ⟨ih.elim id (·.1), .refl⟩
    · exact ih.imp (fun h' => h'.tail (st b c e h)) fun h' => ⟨h'.1, h'.2.tail (st b c e h)⟩

theorem reach_mono (v : A) (α : Arc A G) (hv : σ v = none) (a b : A) (h : I.Reach P s σ a b) : I.Reach P s (Function.update σ v (some α)) a b := by
  refine Relation.ReflTransGen.mono (fun b c h => ?_) _ _ h
  rcases h with ⟨β, h⟩ | h
  · exact .load b β (by rw [Function.update_of_ne (fun e => by rw [e, hv] at h; cases h)]; exact h)
  · exact .frz b h

/-- **loading one more agent**: this gives a loading, and still no walk returns -/
theorem Load.add (L : I.Load P σ R) (ac : I.Acyc P s σ) (hP : I.Maximal P) (hs : I.Succ P s) (v : A) (α : Arc A G) (hv : σ v = none)
    (hh : I.InS P v ∨ I.InU P v) (ha : I.IsArc P v α) (hm : ∃ g ∈ α.T, g ∈ I.zone P v) (hl : I.Soft P α.x → σ α.x ≠ none)
    (hd : ∀ m β, m ∉ R → σ m = some β → Disjoint α.D β.D) (hK : ∀ l β, l ∈ R → σ l = some β → ¬ I.K β.x ⊂ α.T) :
    I.Load P (Function.update σ v (some α)) R ∧ I.Acyc P s (Function.update σ v (some α)) := by
  have hvR : v ∉ R := fun h => by obtain ⟨β, e, _⟩ := L.rel v h; rw [hv] at e; cases e
  have hho := I.host_of P v hh
  have up : ∀ m β, Function.update σ v (some α) m = some β → (m = v ∧ β = α) ∨ (m ≠ v ∧ σ m = some β) := fun m β h => by
    by_cases e : m = v
    · subst e; rw [Function.update_self] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
    · rw [Function.update_of_ne e] at h; exact Or.inr ⟨e, h⟩
  have old : ∀ m, σ m ≠ none → m ≠ v := fun m h e => h (e ▸ hv)
  have ld : ∀ y j, I.Land P σ y j → I.Land P (Function.update σ v (some α)) y j := fun y j ⟨β, h, h'⟩ =>
    ⟨β, by rw [Function.update_of_ne (old y (by rw [h]; simp))]; exact h, h'⟩
  constructor
  · refine ⟨fun m β h => ?_, fun m β h => ?_, fun m β h => ?_, fun m β h hj => ?_, fun m m' β β' hne h1 h2 h h' => ?_, fun m h => ?_, fun l m β γ h1 h2 h h' => ?_⟩
    · rcases up m β h with ⟨rfl, rfl⟩ | ⟨_, h⟩; exacts [hh, L.host m β h]
    · rcases up m β h with ⟨rfl, rfl⟩ | ⟨_, h⟩; exacts [ha, L.arc m β h]
    · rcases up m β h with ⟨rfl, rfl⟩ | ⟨_, h⟩; exacts [hm, L.meet m β h]
    · have : σ β.x ≠ none := by rcases up m β h with ⟨rfl, rfl⟩ | ⟨_, h⟩; exacts [hl hj, L.land m β h hj]
      rw [Function.update_of_ne (old _ this)]; exact this
    · rcases up m β h with ⟨rfl, rfl⟩ | ⟨_, h⟩ <;> rcases up m' β' h' with ⟨rfl, rfl⟩ | ⟨_, h'⟩
      · exact absurd rfl hne
      · exact hd m' β' h2 (by assumption)
      · exact (hd m β h1 (by assumption)).symm
      · exact L.cost m m' β β' hne h1 h2 (by assumption) (by assumption)
    · obtain ⟨β, e, h1, h2, h3⟩ := L.rel m h
      refine ⟨β, by rw [Function.update_of_ne (old m (by rw [e]; simp))]; exact e, h1, h2, h3.imp id fun ⟨w, hw, hw', h4⟩ => ⟨w, hw, ?_, ?_⟩⟩
      · rw [Function.update_of_ne (old w hw')]; exact hw'
      · exact Relation.ReflTransGen.mono ld _ _ h4
    · rcases up l β h with ⟨e, _⟩ | ⟨_, h⟩
      · exact absurd (e ▸ h1) hvR
      rcases up m γ h' with ⟨rfl, rfl⟩ | ⟨_, h'⟩
      exacts [hK l β h1 ‹_›, L.noK l m β γ h1 h2 h h']
  · intro y hy
    -- a returning walk passes through `v`
    have hr : I.Reach P s σ α.x v := by
      obtain ⟨c, h1, h2⟩ := Relation.TransGen.head'_iff.1 hy
      by_cases e : y = v
      · subst e
        have hc : c = α.x := by
          rcases h1 with ⟨β, h⟩ | h
          · rw [Function.update_self] at h; cases h; rfl
          · exact absurd h hho.1
        subst hc
        exact (reach_update y α _ _ h2 hho.1).elim id (·.1)
      · have h1' : I.Step P s σ y c := by
          rcases h1 with ⟨β, h⟩ | h
          · rw [Function.update_of_ne e] at h; exact .load y β h
          · exact .frz y h
        rcases reach_update v α _ _ h2 hho.1 with h3 | ⟨h3, h4⟩
        · exact absurd (Relation.TransGen.head' h1' h3) (ac y)
        · exact (h4.tail h1').trans h3
    have ht := I.arc_two P hP v hho α ha
    have hna : ¬ I.Act P σ v := fun h => h.elim (fun h => h hv) hho.1
    have r := L.close ac hP hs v α.x α.T α.D hna hr (.full hh ha) ht.2 (fun y _ => by
      unfold gD
      cases e : σ y with
      | none => exact disjoint_empty_right _
      | some β =>
        dsimp only
        split_ifs with h
        exacts [disjoint_empty_right _, hd y β h e]) fun l β h1 h2 _ => hK l β h1 h2
    by_cases hj : I.Soft P α.x ∧ α.T = I.K α.x
    · refine L.stray hP hs α.x hj.1 (hl hj.1) (fun y h => ?_) r fun y hy => ?_
      · have := L.land_only hP y α.x v α h hh ha rfl
        obtain ⟨β, e, _⟩ := h; rw [← this, hv] at e; cases e
      · have hyv : y ≠ v := fun e => hna (e ▸ ((I.mem_walk ..).1 hy).2)
        exact ⟨mem_insert_of_mem hy, Function.update_of_ne hyv .., Function.update_of_ne hyv ..⟩
    · exact r.no_hard hP hs v (mem_insert_self ..) (by simp only [Function.update_self]; exact ⟨ht.1, hj⟩) (by rw [Function.update_self]; exact ht.2)
end

end Core
end EFX.K4
