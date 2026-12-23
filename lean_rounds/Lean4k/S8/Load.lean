import Lean4k.S8.Run
/-! # Loaded agents (ALGO_TARGET4, Section 5) and the map on them -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the arcs of the loaded agents. The arcs of the agents in `Ch` are carried out cheaply, and their costs are not set aside. -/
structure Ld (A G : Type) where
  σ : A → Option (Arc A G)
  Ch : Finset A

/-- the cost that is set aside for `m` -/
def Ld.cost (L : Ld A G) (m : A) : Finset G := match L.σ m with
  | some α => if m ∈ L.Ch then ∅ else α.D
  | none => ∅

def Ld.add (L : Ld A G) (v : A) (α : Arc A G) : Ld A G := ⟨Function.update L.σ v (some α), L.Ch⟩
def Ld.chp (L : Ld A G) (m : A) : Ld A G := ⟨L.σ, insert m L.Ch⟩

omit [Fintype G] [DecidableEq G] in
theorem Ld.add_lt (L : Ld A G) (v : A) (α : Arc A G) (h : L.σ v = none) :
    (univ.filter fun j => (L.add v α).σ j = none).card < (univ.filter fun j => L.σ j = none).card := by
  refine card_lt_card ⟨fun j hj => ?_, fun hs => ?_⟩
  · have h1 := (mem_filter.1 hj).2
    refine mem_filter.2 ⟨mem_univ j, ?_⟩
    by_cases e : j = v
    · rw [e]; exact h
    · have h3 : (L.add v α).σ j = L.σ j := Function.update_of_ne e _ _
      exact h3.symm.trans h1
  · have h1 := (mem_filter.1 (hs (mem_filter.2 ⟨mem_univ v, h⟩))).2
    have h2 : (L.add v α).σ v = some α := Function.update_self ..
    rw [h2] at h1; cases h1

section
variable {P : State A G} {C : A → Option A} (F : I.Frame P C)

/-- the next agent: the exit of the arc, or `s(x)` for a frozen agent or a member of `H` -/
def Ld.Nx (L : Ld A G) (x y : A) : Prop :=
  (∃ α, L.σ x = some α ∧ y = α.x) ∨ (L.σ x = none ∧ (I.Frozen P x ∨ I.InH P x) ∧ y = F.nx x)

def Ld.Reach (L : Ld A G) : A → A → Prop := Relation.ReflTransGen (L.Nx I F)

/-- a chain of landings -/
def Ld.Chain (P : State A G) (L : Ld A G) : A → A → Prop := Relation.ReflTransGen fun x y => ∃ α, L.σ x = some α ∧ I.IsLanding P x α ∧ y = α.x

/-- the static conditions -/
structure Ld.Ok (L : Ld A G) : Prop where
  host : ∀ m α, L.σ m = some α → I.InS P m ∨ I.InU P m
  S : ∀ o, I.InS P o → ∃ α, L.σ o = some α ∧ I.IsOption P o α
  com : ∀ u x, C u = some x → L.σ u = some ⟨x, I.T3 x, [], I.cst P u x⟩ ∧ u ∉ L.Ch
  arc : ∀ m α, L.σ m = some α → I.IsOption P m α ∨ I.IsLanding P m α
  /-- a landing goes to a loaded agent -/
  tl : ∀ m α, L.σ m = some α → I.IsLanding P m α → (L.σ α.x).isSome
  mz : ∀ m α, L.σ m = some α → ∃ g ∈ α.T, g ∈ I.zone P m
  gj : ∀ m α, L.σ m = some α → C m = none → α.D ⊆ I.GJ P C
  dj : ∀ m m', m ≠ m' → Disjoint (L.cost m) (L.cost m')
  /-- `m ∈ Ch` hands only `b` to `z_t`, or only its top to an agent of `H` from which the walk leads to some `z_t` -/
  ch : ∀ m ∈ L.Ch, ∃ α, L.σ m = some α ∧ I.IsOption P m α ∧
    ((I.ZU P α.x ∧ I.b α.x ∉ J P) ∨ (I.HZ P F.nx α.x ∧ ¬ I.Locked α.x ∧ I.a α.x ∈ I.zone P m))
  /-- (E4): an edge that is handed out in full does not strictly contain `K_f` for an agent `f` that falls -/
  safe : ∀ l ∈ L.Ch, ∀ α, L.σ l = some α → I.ZU P α.x → ∀ m β, L.σ m = some β → m ∉ L.Ch → ¬ I.K α.x ⊂ β.T

/-- when the arc `β` can be carried out cheaply: the exit is some `z_t` and `b` is not in the cost, or the exit is in `H` and the walk from it leads to some `z_t` -/
def Rel (F : I.Frame P C) (β : Arc A G) : Prop := (I.ZU P β.x ∧ I.b β.x ∉ β.D) ∨ (I.HZ P F.nx β.x ∧ β.D ≠ ∅)

/-- an agent of `U` that is carried out cheaply was reached by landings from a lazy agent -/
def Ld.Chs (P : State A G) (L : Ld A G) (Bad : A → Prop) : Prop := ∀ l ∈ L.Ch, I.InS P l ∨ ∃ v, I.Lazy P v ∧ ¬ Bad v ∧ L.Chain I P v l

def Ld.Acyc (L : Ld A G) : Prop := ∀ x, ¬ Relation.TransGen (L.Nx I F) x x

variable {F}
variable {L : Ld A G}

theorem Ld.nx_fun {x y y' : A} (h : L.Nx I F x y) (h' : L.Nx I F x y') : y = y' := by
  rcases h with ⟨α, h1, h2⟩ | ⟨h1, _, h2⟩ <;> rcases h' with ⟨β, h1', h2'⟩ | ⟨h1', _, h2'⟩
  · rw [h1] at h1'; cases h1'; rw [h2, h2']
  · rw [h1] at h1'; cases h1'
  · rw [h1] at h1'; cases h1'
  · rw [h2, h2']

/-- 5.2: a soft agent is the exit of at most one landing -/
theorem Ld.land_unique (hP : I.Max2 P) (h : L.Ok I F) (m m' : A) (α α' : Arc A G) (h1 : L.σ m = some α) (h1' : L.σ m' = some α')
    (h2 : I.IsLanding P m α) (h2' : I.IsLanding P m' α') (e : α.x = α'.x) : m = m' := by
  by_contra hne
  obtain ⟨g, hg, hgz⟩ := h.mz m α h1
  have hh := h.host m α h1
  have hh' := h.host m' α' h1'
  obtain ⟨f, hf⟩ := I.deliver_landing P hP m' hh' α' h2'
  rw [h2.2.2.1, e, ← h2'.2.2.1] at hg
  rcases mem_union.1 (hf.wsub hg) with hz | hD
  · exact disjoint_left.1 (I.zone_disj P hP m m' hh hh' hne) hgz hz
  · exact disjoint_left.1 (I.zone_disj_J P m) hgz (hf.dJ hD)

/-- every agent on a walk that is not an unloaded agent of `U` has a next agent -/
theorem Ld.next (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (h : L.Ok I F) (x y : A) (hxy : L.Nx I F x y) : (I.InU P y ∧ L.σ y = none) ∨ ∃ z, L.Nx I F y z := by
  have fin : I.Dom P y ∨ I.InU P y ∨ (L.σ y).isSome → (I.InU P y ∧ L.σ y = none) ∨ ∃ z, L.Nx I F y z := by
    intro hy
    rcases hs : L.σ y with _ | β
    · rcases hy with (hy | hy | hy) | hy | hy
      · exact Or.inr ⟨_, Or.inr ⟨hs, Or.inl hy, rfl⟩⟩
      · obtain ⟨β, hβ, _⟩ := h.S y hy
        rw [hs] at hβ; cases hβ
      · exact Or.inr ⟨_, Or.inr ⟨hs, Or.inr hy, rfl⟩⟩
      · exact Or.inl ⟨hy, rfl⟩
      · rw [hs] at hy; cases hy
    · exact Or.inr ⟨_, Or.inl ⟨β, hs, rfl⟩⟩
  rcases hxy with ⟨α, hα, rfl⟩ | ⟨_, hx, rfl⟩
  · rcases h.arc x α hα with ho | hl
    · obtain ⟨o, _, _, _, _, hh⟩ := I.option_host P hP x (h.host x α hα) α ho
      rcases I.live_cases P hP.toTT h0 _ (I.hard_live P _ _ hh) with h' | h' | h' | h'
      · exact fin (Or.inl (Or.inl h'))
      · exact fin (Or.inl (Or.inr (Or.inl h')))
      · exact fin (Or.inl (Or.inr (Or.inr (by by_contra hc; exact ho.1 ⟨h', hc⟩))))
      · exact fin (Or.inr (Or.inl h'))
    · exact fin (Or.inr (Or.inr (h.tl x α hα hl)))
  · rcases hx with ⟨g, hg, hn⟩ | hx
    · have hE := (F.frz x g hg hn).1
      have hh : I.Hard P (F.nx x) {g} := ⟨hE, fun h => I.K_ne_single _ h.1.1.1 g h.2.symm⟩
      rcases I.live_cases P hP.toTT h0 _ (I.hard_live P _ _ hh) with h' | h' | h' | h'
      · exact fin (Or.inl (Or.inl h'))
      · exact fin (Or.inl (Or.inr (Or.inl h')))
      · exact absurd hE ((I.lemma4_4a P hP _ h').2.1 g)
      · exact fin (Or.inr (Or.inl h'))
    · rcases F.hh x hx with h' | ⟨h', _⟩
      · rcases I.hard_owner P hP.toTT _ _ h'.2 (I.inQ_card P x (I.inH_InQ P x hx)).ge with h2 | h2 | h2
        · exact fin (Or.inl (Or.inl h2))
        · exact fin (Or.inl (Or.inr (Or.inl h2)))
        · exact absurd h2 h'.1
      · exact fin (Or.inl (Or.inr (Or.inr h')))

/-- a walk ends at an unloaded agent of `U` -/
theorem Ld.end_exists (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) 
    (h : L.Ok I F) (ha : L.Acyc I F) (x y : A) (hxy : L.Nx I F x y) :
    ∃ n, L.Reach I F y n ∧ I.InU P n ∧ L.σ n = none := by
  have wf : WellFounded fun a b => Relation.TransGen (L.Nx I F) b a := by
    have : Std.Irrefl fun a b => Relation.TransGen (L.Nx I F) b a := ⟨ha⟩
    have : IsTrans A fun a b => Relation.TransGen (L.Nx I F) b a := ⟨fun _ _ _ h h' => h'.trans h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  induction y using wf.induction generalizing x with
  | _ y ih =>
    rcases Ld.next I hP h0 h x y hxy with h1 | ⟨z, hz⟩
    · exact ⟨y, Relation.ReflTransGen.refl, h1⟩
    · obtain ⟨n, hn, h1⟩ := ih z (Relation.TransGen.single hz) y hz
      exact ⟨n, Relation.ReflTransGen.head hz hn, h1⟩
end

end Core
end EFX.K4
