import Lean4k.S6.Improve
import Lean4k.S5.Moves
import Lean4k.S5.L5_2
/-! # The common form of all exchanges of the path (ALGO 3.1) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- The data of an exchange. The agents of `St` take `sb` from `J`. Every `y ∈ W` hands `gv y` to `tg y`; inside its zone the agents `m` with
`f y m = some B` get new bases; it uses the goods `D y` of `J`. An agent that gets something and is not in `W` gives its base to `J`. -/
structure Flow (A G : Type) where
  St : Finset A
  sb : A → Finset G
  W : Finset A
  tg : A → A
  gv : A → Finset G
  f : A → A → Option (Finset G)
  D : A → Finset G

/-- `m` gets the base `B` -/
def Flow.Recv (X : Flow A G) (m : A) (B : Finset G) : Prop := (m ∈ X.St ∧ B = X.sb m) ∨ ∃ y ∈ X.W, X.tg y = m ∧ B = X.gv y

/-- some good of `K_y` is in `J` or in a base with at most two goods -/
def KOk (P : State A G) (y : A) : Prop := ∃ g ∈ I.K y, g ∈ J P ∨ ∃ i, g ∈ P i ∧ (P i).card ≤ 2

/-- what an agent may get -/
inductive Gets (P : State A G) (m : A) (B : Finset G) : Prop
  | edge : I.Hard P m B → Gets P m B
  | top : I.InH P m → ¬ I.Locked m → B = {I.a m} → Gets P m B
  | soft : I.Soft P m → B = I.K m → Gets P m B
  | fall : I.Zt P m → I.LowT P (I.a m) → B = {I.b m} → I.KOk P m → Gets P m B
  | fallK : I.Zt P m → I.LowT P (I.a m) → B = I.K m → Gets P m B

structure Flow.Ok (P : State A G) (X : Flow A G) : Prop where
  sJ : ∀ z ∈ X.St, X.sb z ⊆ J P
  s2 : ∀ z ∈ X.St, (X.sb z).card ≤ 2
  sd : ∀ z ∈ X.St, ∀ z' ∈ X.St, z ≠ z' → Disjoint (X.sb z) (X.sb z')
  sD : ∀ z ∈ X.St, ∀ y ∈ X.W, Disjoint (X.sb z) (X.D y)
  DD : ∀ y ∈ X.W, ∀ y' ∈ X.W, y ≠ y' → Disjoint (X.D y) (X.D y')
  del : ∀ y ∈ X.W, I.Deliver P y (X.f y) (X.gv y) (X.D y)
  nq : ∀ y ∈ X.W, ¬ I.InQ0 P y
  inj : ∀ y ∈ X.W, ∀ y' ∈ X.W, X.tg y = X.tg y' → y = y'
  nst : ∀ y ∈ X.W, X.tg y ∉ X.St
  back : ∀ y ∈ X.W, y ∈ X.St ∨ ∃ y' ∈ X.W, X.tg y' = y
  gets : ∀ m B, X.Recv m B → ¬ I.InQ0 P m ∧ I.Gets P m B ∧ (I.Frozen P m → m ∈ X.W)
  frz : ∀ y ∈ X.W, I.Frozen P y → X.gv y = P y ∧ ∀ g, P y = {g} → I.LowT P g → I.Low P (X.tg y) ∧ I.a (X.tg y) = g
  clm : ∀ y ∈ X.W, 3 ≤ (X.gv y).card → (I.InS P y ∨ I.InU P y) ∧ I.Claim P (I.cend P y) (X.tg y) (X.gv y) ∧
    (I.cend P y ≠ y → X.f y (I.cend P y) = some (I.E P (I.cend P y)))

/-- `P'` is the state after the exchange `X` -/
structure Flow.Res (P : State A G) (X : Flow A G) (P' : State A G) : Prop where
  ex : I.Exch P P'
  recv : ∀ m B, X.Recv m B → P' m = B
  inner : ∀ y ∈ X.W, ∀ m B, X.f y m = some B → P' m = B
  same : ∀ m, (∀ B, ¬ X.Recv m B) → (∀ y ∈ X.W, X.f y m = none) → P' m = P m

theorem Gets.ne {P : State A G} {m : A} {B : Finset G} (h : I.Gets P m B) : B ≠ P m := by
  rcases h with h | ⟨h, _, e⟩ | ⟨h, e⟩ | ⟨h, _, e, _⟩ | ⟨h, _, e⟩
  · intro e; rw [e] at h
    obtain ⟨g, hg⟩ := I.edge_nonempty _ _ _ h.1
    exact disjoint_left.1 (I.edge_disj _ h.1) hg hg
  · intro e'; have := I.inQ_card P m (I.inH_InQ P m h); rw [← e', e] at this; simp at this
  · rw [e, h.2.2]; exact I.K_ne_single _ h.1.1 _
  · rw [e, h.2]; exact fun h => I.ne_ab m (singleton_injective h).symm
  · rw [e, h.2]; exact I.K_ne_single _ h.1.1 _

/-- **every flow gives an exchange** -/
theorem flow_state (P : State A G) (hP : I.Max2 P) (X : Flow A G) (h : X.Ok I P) : ∃ P', X.Res I P P' := by
  classical
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  have fQ : ∀ y ∈ X.W, ∀ m B, X.f y m = some B → I.InQ0 P m := fun y hy m B hm =>
    (Frame.desc_cases ((h.del y hy).dom m B hm).1).resolve_left ((h.del y hy).dom m B hm).2.1
  have ffree : ∀ y ∈ X.W, ∀ m B, X.f y m = some B → I.Free P m := fun y hy m B hm => (I.lemma4_4a P hP m (fQ y hy m B hm).1).1
  have fcard : ∀ y ∈ X.W, ∀ m B, X.f y m = some B → B.card ≤ 2 := fun y hy m B hm => by
    rcases ((h.del y hy).dom m B hm).2.2 with e | ⟨k, _, e⟩ <;> rw [e]
    · exact (I.E_card P m (fQ y hy m B hm).1).le
    · exact card_le_two
  have root : ∀ y ∈ X.W, ∀ y' ∈ X.W, ∀ x, I.Desc P y x → I.Desc P y' x → y = y' := fun y hy y' hy' x d d' =>
    I.root_unique P hP.toTT y y' x d d' (h.nq y hy) (h.nq y' hy')
  let N : Option A → A → Finset G → Prop := fun i m B => match i with
    | none => m ∈ X.St ∧ B = X.sb m
    | some y => y ∈ X.W ∧ ((X.tg y = m ∧ B = X.gv y) ∨ X.f y m = some B)
  let Src : Option A → Finset G := fun i => match i with
    | none => X.St.biUnion X.sb
    | some y => I.zone P y ∪ X.D y
  have hN : ∀ i m B, N i m B → X.Recv m B ∨ ∃ y ∈ X.W, X.f y m = some B := by
    rintro (_ | y) m B hh
    · exact Or.inl (Or.inl hh)
    · rcases hh with ⟨hy, hh | hh⟩
      · exact Or.inl (Or.inr ⟨y, hy, hh⟩)
      · exact Or.inr ⟨y, hy, hh⟩
  have getsub : ∀ m B, I.Gets P m B → B ⊆ I.R m := fun m B hg => by
    rcases hg with h1 | ⟨_, _, e⟩ | ⟨_, e⟩ | ⟨_, _, e, _⟩ | ⟨_, _, e⟩
    · exact I.edge_sub _ h1.1
    · rw [e]; exact I.sub1 _ (I.aR _)
    · rw [e]; exact I.sub2 _ (I.cR _) (I.dR _)
    · rw [e]; exact I.sub1 _ (I.bR _)
    · rw [e]; exact I.sub2 _ (I.cR _) (I.dR _)
  obtain ⟨P', hst, e1, e2⟩ := I.apply_moves P hP.valid.toIsState N Src
    (by
      intro i m B hh
      rcases hN i m B hh with hh | ⟨y, hy, hh⟩
      · exact getsub m B (h.gets m B hh).2.1
      · have hq := fQ y hy m B hh
        rcases ((h.del y hy).dom m B hh).2.2 with e | ⟨k, hk, e⟩ <;> rw [e]
        · exact sdiff_subset
        · exact I.sub2 m (mem_sdiff.1 (I.tq_mem P m hq.1)).1 (hP.valid.sub m hk))
    (by
      rintro (_ | y) m B hh
      · obtain ⟨h1, rfl⟩ := hh; exact subset_biUnion_of_mem X.sb h1
      · rcases hh with ⟨hy, ⟨rfl, rfl⟩ | hh⟩
        · exact (h.del y hy).wsub
        · exact (h.del y hy).sub m B hh)
    (by
      have key : ∀ y ∈ X.W, Disjoint (X.St.biUnion X.sb) (I.zone P y ∪ X.D y) := fun y hy => by
        rw [disjoint_biUnion_left]; intro z hz
        rw [disjoint_union_right]
        exact ⟨disjoint_left.2 fun g hg hg' => disjoint_left.1 (I.zone_disj_J P _) hg' (h.sJ z hz hg), h.sD z hz y hy⟩
      rintro (_ | y) (_ | y') m m' B B' hh hh' hne
      · exact absurd rfl hne
      · exact key y' hh'.1
      · exact (key y hh.1).symm
      · have hne : y ≠ y' := fun e => hne (e ▸ rfl)
        have hJ : ∀ y ∈ X.W, ∀ y' , Disjoint (I.zone P y') (X.D y) := fun y hy y' => disjoint_left.2 fun g hg hg' =>
          disjoint_left.1 (I.zone_disj_J P _) hg ((h.del y hy).dJ hg')
        show Disjoint (I.zone P y ∪ X.D y) (I.zone P y' ∪ X.D y')
        rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
        refine ⟨⟨disjoint_left.2 fun g hg hg' => ?_, hJ y' hh'.1 y⟩, (hJ y hh.1 y').symm, h.DD y hh.1 y' hh'.1 hne⟩
        obtain ⟨x, hx, hgx⟩ := (I.mem_zone P y g).1 hg
        obtain ⟨x', hx', hgx'⟩ := (I.mem_zone P y' g).1 hg'
        obtain rfl := uh hgx hgx'
        exact hne (root y hh.1 y' hh'.1 x hx hx'))
    (by
      rintro (_ | y) m m' B B' hh hh' hne
      · rw [hh.2, hh'.2]; exact h.sd m hh.1 m' hh'.1 hne
      · rcases hh with ⟨hy, ⟨h1, rfl⟩ | hh⟩ <;> rcases hh' with ⟨_, ⟨h2, rfl⟩ | hh'⟩
        · exact absurd (h1.symm.trans h2) hne
        · exact ((h.del y hy).wdisj m' B' hh').symm
        · exact (h.del y hy).wdisj m B hh
        · exact (h.del y hy).disj m m' B B' hne hh hh')
    (by
      have rq : ∀ m B, X.Recv m B → ∀ y ∈ X.W, ∀ B', X.f y m ≠ some B' := fun m B hr y hy B' hf => (h.gets m B hr).1 (fQ y hy m B' hf)
      rintro (_ | y) (_ | y') m B B' hh hh'
      · rw [hh.2, hh'.2]
      · rcases hh' with ⟨hy', ⟨h1, _⟩ | hh'⟩
        · exact absurd (h1 ▸ hh.1) (h.nst y' hy')
        · exact absurd hh' (rq m B (Or.inl hh) y' hy' B')
      · rcases hh with ⟨hy', ⟨h1, _⟩ | hh⟩
        · exact absurd (h1 ▸ hh'.1) (h.nst y hy')
        · exact absurd hh (rq m B' (Or.inl hh') y hy' B)
      · rcases hh with ⟨hy, ⟨h1, h2⟩ | hh⟩ <;> rcases hh' with ⟨hy', ⟨h3, h4⟩ | hh'⟩
        · rw [h2, h4, h.inj y hy y' hy' (h1.trans h3.symm)]
        · exact absurd hh' (rq m B (Or.inr ⟨y, hy, h1, h2⟩) y' hy' B')
        · exact absurd hh (rq m B' (Or.inr ⟨y', hy', h3, h4⟩) y hy B)
        · have := root y hy y' hy' m ((h.del y hy).dom m B hh).1 ((h.del y' hy').dom m B' hh').1
          subst this; exact Option.some.inj (hh.symm.trans hh'))
    (by
      rintro (_ | y) m B g x hh hg hx
      · rw [hh.2] at hg; exact absurd hx ((mem_J P g).1 (h.sJ m hh.1 hg) x)
      · have hy := hh.1
        by_cases hxy : x = y
        · subst hxy
          rcases h.back x hy with h1 | ⟨y', hy', e⟩
          · exact ⟨none, _, h1, rfl⟩
          · exact ⟨some y', _, hy', Or.inl ⟨e, rfl⟩⟩
        · cases hfx : X.f y x with
          | some B' => exact ⟨some y, B', hy, Or.inr hfx⟩
          | none =>
            exfalso
            have := (h.del y hy).fresh x g hx hxy hfx
            rcases hh.2 with ⟨_, rfl⟩ | hh
            · exact this.1 hg
            · exact this.2 m B hh hg)
  have r1 : ∀ m B, X.Recv m B → P' m = B := by
    rintro m B (hr | ⟨y, hy, hr⟩)
    · exact e1 none m B hr
    · exact e1 (some y) m B ⟨hy, Or.inl hr⟩
  have r2 : ∀ y ∈ X.W, ∀ m B, X.f y m = some B → P' m = B := fun y hy m B hf => e1 (some y) m B ⟨hy, Or.inr hf⟩
  have r3 : ∀ m, (∀ B, ¬ X.Recv m B) → (∀ y ∈ X.W, X.f y m = none) → P' m = P m := fun m h1 h2 => e2 m fun i B hh => by
    rcases hN i m B hh with hh | ⟨y, hy, hh⟩
    · exact h1 B hh
    · rw [h2 y hy] at hh; cases hh
  have cs : ∀ m, P' m ≠ P m → X.Recv m (P' m) ∨ ∃ y ∈ X.W, X.f y m = some (P' m) := by
    intro m hne
    by_cases hr : ∃ B, X.Recv m B
    · obtain ⟨B, hr⟩ := hr; exact Or.inl ((r1 m B hr).symm ▸ hr)
    · by_cases hf : ∃ y ∈ X.W, X.f y m ≠ none
      · obtain ⟨y, hy, hf⟩ := hf
        obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 hf
        exact Or.inr ⟨y, hy, by rw [r2 y hy m B hB]; exact hB⟩
      · push Not at hr hf; exact absurd (r3 m hr hf) hne
  have wne : ∀ y ∈ X.W, P' y ≠ P y := fun y hy => by
    rcases h.back y hy with h1 | ⟨y', hy', e⟩
    · have hr : X.Recv y _ := Or.inl ⟨h1, rfl⟩
      rw [r1 y _ hr]; exact (h.gets y _ hr).2.1.ne I
    · have hr : X.Recv y _ := Or.inr ⟨y', hy', e, rfl⟩
      rw [r1 y _ hr]; exact (h.gets y _ hr).2.1.ne I
  have frW : ∀ y, I.Frozen P y → P' y ≠ P y → y ∈ X.W := fun y hfr hne => by
    rcases cs y hne with hr | ⟨y', hy', hf⟩
    · exact (h.gets y _ hr).2.2 hfr
    · exact absurd hfr (ffree y' hy' y _ hf)
  have hand : ∀ y ∈ X.W, P' (X.tg y) = X.gv y := fun y hy => r1 _ _ (Or.inr ⟨y, hy, rfl, rfl⟩)
  have fallm : ∀ m, I.Zt P m → I.LowT P (I.a m) → P' m ≠ P m → ∃ m', I.Low P m' ∧ I.a m' = I.a m ∧ P' m' = {I.a m} := fun m hz hl hne => by
    obtain ⟨u, hu, hua⟩ := id hl
    have hfr : I.Frozen P m := ⟨_, hz.2, u, hua ▸ I.need_a u _ hu.2⟩
    have hw := frW m hfr hne
    obtain ⟨h1, h2⟩ := h.frz m hw hfr
    obtain ⟨h3, h4⟩ := h2 _ hz.2 hl
    exact ⟨X.tg m, h3, h4, by rw [hand m hw, h1, hz.2]⟩
  refine ⟨P', ?_, r1, r2, r3⟩
  refine I.exch_of P P' hst (fun y hne => ?_) (fun y g hy hn hne => ?_) (fun x hne h3 => ?_) (fun y hz e => ?_)
  · rcases cs y hne with hr | ⟨y', hy', hf⟩
    · rcases (h.gets y _ hr).2.1 with h1 | ⟨h1, h2, e⟩ | ⟨h1, e⟩ | ⟨h1, h2, e, _⟩ | ⟨h1, h2, e⟩
      · exact .edge h1
      · exact .top h1 h2 e
      · exact .soft h1 e
      · obtain ⟨m, a1, a2, a3⟩ := fallm y h1 h2 hne; exact .fall m h1 e a1 a2 a3
      · obtain ⟨m, a1, a2, a3⟩ := fallm y h1 h2 hne; exact .fallK m h1 e a1 a2 a3
    · have hq := fQ y' hy' y _ hf
      rcases ((h.del y' hy').dom y _ hf).2.2 with e | ⟨k, hk, e⟩
      · exact .edge ⟨(I.tab_edge _ _ _ hq.1).2 e, fun h'' => I.inU_not_Q P _ (Or.inl h''.1) hq.1⟩
      · exact .path k hq hk e
  · have hw := frW y ⟨g, hy, hn⟩ hne
    obtain ⟨h1, h2⟩ := h.frz y hw ⟨g, hy, hn⟩
    exact ⟨X.tg y, by rw [hand y hw, h1, hy], h2 g hy⟩
  · rcases cs x hne with hr | ⟨y, hy, hf⟩
    swap
    · have := fcard y hy x _ hf; omega
    rcases id hr with ⟨hs, e⟩ | ⟨y, hy, e, e'⟩
    · have := h.s2 x hs; rw [← e] at this; omega
    · rw [e'] at h3
      obtain ⟨h1, h2, h4⟩ := h.clm y hy h3
      have hU : I.InS P (I.cend P y) ∨ ∃ u, I.InU P u ∧ I.cend P y = I.cend P u := by
        rcases h1 with h1 | h1
        · rw [I.cend_one P hP y h1.2.2.1]; exact Or.inl h1
        · exact Or.inr ⟨y, h1, rfl⟩
      refine ⟨_, hU, by rw [e', ← e]; exact h2, ?_, fun hq => ?_⟩
      · by_cases ec : I.cend P y = y
        · rw [ec]; exact wne y hy
        · rw [r2 y hy _ _ (h4 ec)]
          have hq := fQ y hy _ _ (h4 ec)
          have ht := I.tq_mem P _ hq.1
          exact fun h' => (mem_sdiff.1 ht).2 (by rw [← h']; exact ht)
      · by_cases ec : I.cend P y = y
        · exact absurd (ec ▸ hq) (h.nq y hy)
        · exact r2 y hy _ _ (h4 ec)
  · have hne : P' y ≠ P y := by rw [e, hz.2]; exact fun h => I.ne_ab y (singleton_injective h).symm
    rcases cs y hne with hr | ⟨y', hy', hf⟩
    · rcases (h.gets y _ hr).2.1 with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h1⟩ | ⟨h1, _, e'⟩
      · rw [e, ] at h1; exact absurd (hz.2 ▸ h1.1) (I.no_need_a y _)
      · exact absurd (I.inH_InQ P y h1) (I.zt_facts' P y hz).2.1
      · exact absurd (Or.inl h1) (I.zt_facts' P y hz).1
      · exact h1
      · exact absurd (e.symm.trans e').symm (I.K_ne_single _ h1.1.1 _)
    · exact absurd (fQ y' hy' y _ hf).1 (I.zt_facts' P y hz).2.1

/-- `z = z_t` falls in the exchange `X` -/
def Flow.Fall (P : State A G) (X : Flow A G) (z : A) : Prop := I.Zt P z ∧ (X.Recv z {I.b z} ∨ X.Recv z (I.K z))

theorem Flow.Res.fall_iff {P P' : State A G} {X : Flow A G} (hX : X.Ok I P) (h : X.Res I P P') (z : A) : I.Falls P P' z ↔ X.Fall I P z := by
  refine and_congr_right fun hz => ⟨fun hf => ?_, fun hf => hf.imp (h.recv _ _) (h.recv _ _)⟩
  by_cases hr : ∃ B, X.Recv z B
  · obtain ⟨B, hr⟩ := hr
    have := h.recv z B hr
    rw [this] at hf
    rcases hf with e | e
    · rw [e] at hr; exact Or.inl hr
    · rw [e] at hr; exact Or.inr hr
  · push Not at hr
    exfalso
    have := h.same z hr fun y hy => by
      by_contra hf
      obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 hf
      have hq := (Frame.desc_cases ((hX.del y hy).dom z B hB).1).resolve_left ((hX.del y hy).dom z B hB).2.1
      exact (I.zt_facts' P z hz).2.1 hq.1
    rw [this, hz.2] at hf
    rcases hf with e | e
    · exact I.ne_ab z (singleton_injective e)
    · exact I.K_ne_single z hz.1.1 _ e.symm

/-- the exception of Lemma 5.6: no claim with three goods that is handed out contains `K_z` of an agent `z` that falls to `{b_z}` -/
def Flow.NoK (P : State A G) (X : Flow A G) : Prop :=
  ∀ y ∈ X.W, 3 ≤ (X.gv y).card → ∀ z, I.Zt P z → X.Recv z {I.b z} → ¬ I.K z ⊂ X.gv y

theorem flow_tt (P : State A G) (hP : I.Max2 P) (X : Flow A G) (h : X.Ok I P) (hK : X.NoK I P) (P' : State A G) (hr : X.Res I P P') : I.TT P' := by
  refine I.lemma5_6 P P' hP hr.ex fun x z hne h3 hz hzb => ?_
  have hfz : X.Recv z {I.b z} := by
    rcases ((hr.fall_iff I h z).1 ⟨hz, Or.inl hzb⟩).2 with h' | h'
    · exact h'
    · exact absurd ((hr.recv _ _ h').symm.trans hzb) (I.K_ne_single z hz.1.1 _)
  by_cases hx : ∃ B, X.Recv x B
  · obtain ⟨B, hx⟩ := hx
    rw [hr.recv x B hx] at h3 ⊢
    rcases hx with ⟨h1, rfl⟩ | ⟨y, hy, _, rfl⟩
    · have := h.s2 x h1; omega
    · exact hK y hy h3 z hz hfz
  · push Not at hx
    exfalso
    by_cases hf : ∃ y ∈ X.W, X.f y x ≠ none
    · obtain ⟨y, hy, hf⟩ := hf
      obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 hf
      have hq := (Frame.desc_cases ((h.del y hy).dom x B hB).1).resolve_left ((h.del y hy).dom x B hB).2.1
      rw [hr.inner y hy x B hB] at h3
      rcases ((h.del y hy).dom x B hB).2.2 with e | ⟨k, _, e⟩ <;> rw [e] at h3
      · have := I.E_card P x hq.1; omega
      · have := card_le_two (a := I.tq P x) (b := k); omega
    · push Not at hf; exact hne (hr.same x hx hf)

/-- **(Φ,Σ) after a flow** in which no member of H gets only its top: nothing changes, and whoever rises gets exactly the good of an agent that falls -/
theorem flow_even (P : State A G) (hP : I.Max2 P) (X : Flow A G) (h : X.Ok I P) (hK : X.NoK I P) (hH : ∀ m, I.InH P m → ¬ X.Recv m {I.a m})
    (P' : State A G) (hr : X.Res I P P') : I.TT P' ∧ I.Phi P = I.Phi P' ∧ I.Sig P = I.Sig P' ∧
      ∀ m, I.phi m (P m) < I.phi m (P' m) → I.phi m (P' m) = I.phi m (P m) + 1 ∧ ∃ z, X.Fall I P z ∧ P' m = {I.a z} := by
  have hTT := I.flow_tt P hP X h hK P' hr
  have h3 : ∀ y, I.InH P y → P' y ≠ {I.a y} := fun y hy e => by
    have hy2 := I.inQ_card P y (I.inH_InQ P y hy)
    by_cases hx : ∃ B, X.Recv y B
    · obtain ⟨B, hx⟩ := hx
      rw [hr.recv y B hx] at e; exact hH y hy (e ▸ hx)
    · push Not at hx
      rw [hr.same y hx fun z hz => by
        by_contra hf
        obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 hf
        exact ((Frame.desc_cases ((h.del z hz).dom y B hB).1).resolve_left ((h.del z hz).dom y B hB).2.1).2 hy] at e
      rw [e] at hy2; simp at hy2
  have h1 := I.Phi_le P P' hP.toTT hr.ex
  have h2 := I.Sig_le P P' hP.toTT hr.ex h3
  have hm := hP.max P' hTT
  unfold Better2 at hm; push Not at hm
  have e1 : I.Phi P = I.Phi P' := le_antisymm h1 hm.1
  have e2 : I.Sig P = I.Sig P' := le_antisymm h2 (hm.2 e1)
  refine ⟨hTT, e1, e2, fun m hlt => ?_⟩
  by_contra hc
  have : (∀ y, I.Falls P P' y → P' m ≠ {I.a y}) ∨ I.phi m (P m) + 1 < I.phi m (P' m) := by
    by_cases h' : ∃ z, X.Fall I P z ∧ P' m = {I.a z}
    · right; by_contra h''; exact hc ⟨by omega, h'⟩
    · left; push Not at h'; exact fun y hy => h' y ((hr.fall_iff I h y).1 hy)
  have := I.Sig_lt P P' hP.toTT hr.ex h3 m hlt this
  omega

/-- somebody rises who does not get the good of an agent that falls, or rises by 2 -/
theorem flow_strict (P : State A G) (hP : I.Max2 P) (X : Flow A G) (h : X.Ok I P) (hK : X.NoK I P) (hH : ∀ m, I.InH P m → ¬ X.Recv m {I.a m})
    (m : A) (B : Finset G) (hm : X.Recv m B) (hlt : I.phi m (P m) < I.phi m B)
    (hb : (∀ z, X.Fall I P z → B ≠ {I.a z}) ∨ I.phi m (P m) + 1 < I.phi m B) : False := by
  obtain ⟨P', hr⟩ := I.flow_state P hP X h
  have h1 := (I.flow_even P hP X h hK hH P' hr).2.2.2 m
  rw [hr.recv m B hm] at h1
  obtain ⟨h2, z, hz, h3⟩ := h1 hlt
  rcases hb with hb | hb
  · exact hb z hz h3
  · omega

/-- a low agent gets its top from an agent that does not fall. Members of H may take only their tops here. -/
theorem flow_phi (P : State A G) (hP : I.Max2 P) (X : Flow A G) (h : X.Ok I P) (hK : X.NoK I P)
    (m : A) (hm : X.Recv m {I.a m}) (hl : I.Low P m) (hb : ∀ z, X.Fall I P z → I.a z ≠ I.a m) : False := by
  obtain ⟨P', hr⟩ := I.flow_state P hP X h
  have hTT := I.flow_tt P hP X h hK P' hr
  refine hP.max P' hTT (Or.inl (I.Phi_lt P P' hP.toTT hr.ex m hl ⟨hl.1, by rw [hr.recv m _ hm, val_single]⟩ fun y hy e => ?_))
  rw [hr.recv m _ hm] at e
  exact hb y ((hr.fall_iff I h y).1 hy) (singleton_injective e).symm

end Core
end EFX.K4
