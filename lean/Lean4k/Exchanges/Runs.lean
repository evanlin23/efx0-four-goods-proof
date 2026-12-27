import Lean4k.Exchanges.Small
/-! # Exchanges: runs (Definition 4.3 and Lemma 4.4) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- `s` is a choice of the agents `s(y)`: from a frozen agent `y` with base `{g}` to an agent that needs `g`, and to a low agent with the
top `g` if there is one -/
def Succ (P : State A G) (s : A → A) : Prop := ∀ y g, P y = {g} → I.Needed P g →
  I.IsEdge (s y) (P (s y)) {g} ∧ (I.LowT P g → I.Low P (s y) ∧ I.a (s y) = g)

theorem exists_succ (P : State A G) : ∃ s, I.Succ P s := by
  classical
  have : ∀ y, ∃ x, ∀ g, P y = {g} → I.Needed P g → I.IsEdge x (P x) {g} ∧ (I.LowT P g → I.Low P x ∧ I.a x = g) := by
    intro y
    by_cases hf : ∃ g, P y = {g} ∧ I.Needed P g
    swap
    · exact ⟨y, fun g h h' => absurd ⟨g, h, h'⟩ hf⟩
    obtain ⟨g, hg, hn⟩ := hf
    have huniq : ∀ g', P y = {g'} → g' = g := fun g' h => singleton_injective (h.symm.trans hg)
    by_cases hL : I.LowT P g
    · obtain ⟨u, hu, ha⟩ := hL
      refine ⟨u, fun g' h _ => ?_⟩
      rw [huniq g' h]
      exact ⟨ha ▸ I.need_a u _ hu.2, fun _ => ⟨hu, ha⟩⟩
    · obtain ⟨x, hx⟩ := hn
      refine ⟨x, fun g' h _ => ?_⟩
      rw [huniq g' h]
      exact ⟨hx, fun h => absurd h hL⟩
  exact ⟨fun y => (this y).choose, fun y => (this y).choose_spec⟩

/-- in a run with the agents `y 0, …, y (r-1)`, closed if `cl`, the agent `y i` gives to the agent `y j` -/
def Gives (cl : Prop) (r i j : ℕ) : Prop := (j = i + 1 ∧ j < r) ∨ (cl ∧ i + 1 = r ∧ j = 0)

/-- `x` receives fully: `T` is an edge of `x` and the new base -/
def RFull (P P' : State A G) (x : A) (T : Finset G) : Prop := I.IsEdge x (P x) T ∧ P' x = T
/-- `x` falls: it is a leader and receives `{b_x}` or `K_x` -/
def RFall (P P' : State A G) (x : A) (T : Finset G) : Prop := I.Leader P x ∧ (T = {I.b x} ∨ T = I.K x) ∧ P' x = T

/-- **runs**. The agents are `y 0, …, y (r-1)`, the agent `y j` receives the set `H j`, and `P'` is the state after the run. A run is closed if
`cl`, and open otherwise. -/
structure Run (P : State A G) (s : A → A) (cl : Prop) (r : ℕ) (y : ℕ → A) (H : ℕ → Finset G) (P' : State A G) : Prop where
  pos : 0 < r
  two : cl → 2 ≤ r
  inj : ∀ i j, i < r → j < r → y i = y j → i = j
  /-- the agents outside the run keep their bases -/
  out : ∀ x, (∀ i, i < r → y i ≠ x) → P' x = P x
  /-- the first agent of an open run takes loose goods -/
  first : ¬ cl → H 0 ⊆ J P
  /-- the last agent of an open run is free -/
  last : ¬ cl → I.Free P (y (r - 1))
  /-- (R1) -/
  frz : ∀ i j, i < r → Gives cl r i j → I.Frozen P (y i) → y j = s (y i) ∧ H j = P (y i)
  free : ∀ i j, i < r → Gives cl r i j → I.Free P (y i) → H j ⊆ P (y i) ∪ J P
  disj : ∀ i j, i < r → j < r → i ≠ j → Disjoint (H i) (H j)
  /-- (R2) fully, falling, or half. An agent `x` that receives half keeps a good `k` of its base that it does not give. -/
  recv : ∀ j, j < r → I.RFull P P' (y j) (H j) ∨ I.RFall P P' (y j) (H j) ∨
    (I.Pair P (y j) ∧ H j = {I.tq P (y j)} ∧ (∃ i, i < r ∧ Gives cl r i j ∧ I.E P (y j) ⊆ P (y i) ∪ J P) ∧
      ∃ k ∈ P (y j), (∀ l, Gives cl r j l → k ∉ H l) ∧ P' (y j) = {I.tq P (y j), k})
  /-- (R3) -/
  r3 : ∀ i j, i < r → Gives cl r i j → (H j).card = 3 → ∀ z T, z ≠ y i → I.IsEdge z (P z) T → ¬ T ⊂ H j
  r3o : ¬ cl → ∀ z T, I.IsEdge z (P z) T → ¬ T ⊂ H 0
  /-- (R4) -/
  r4 : ∀ j, j < r → I.Leader P (y j) → H j = {I.b (y j)} → (∀ i, i < r → ¬ I.K (y j) ⊂ H i) ∧
    ∃ k ∈ I.K (y j), k ∈ J P ∨ ∃ o, k ∈ P o ∧ (P o).card ≤ 2

/-- the three kinds of agents of a run in Lemma 4.4: what the agent `y j` is and receives -/
def Kind (P : State A G) (cl : Prop) (r : ℕ) (y : ℕ → A) (H : ℕ → Finset G) (j : ℕ) : Prop :=
  (I.Leader P (y j) ∧ (H j = {I.b (y j)} ∨ H j = I.K (y j))) ∨
  ((I.Soft P (y j) ∨ I.Lazy P (y j)) ∧ H j = {I.a (y j)} ∧ ∃ i, i < r ∧ Gives cl r i j ∧ I.Leader P (y i) ∧
    (H i = {I.b (y i)} ∨ H i = I.K (y i))) ∨
  (I.Soft P (y j) ∧ H j = I.K (y j))

section
variable {I} {P : State A G} {s : A → A} {cl : Prop} {r : ℕ} {y : ℕ → A} {H : ℕ → Finset G} {P' : State A G}

theorem Gives.lt {i j : ℕ} (h : Gives cl r i j) : i < r ∧ (0 < r → j < r) := by
  rcases h with h | ⟨_, h1, h2⟩ <;> omega

theorem Gives.left {i i' j : ℕ} (h : Gives cl r i j) (h' : Gives cl r i' j) : i = i' := by
  rcases h with h | ⟨_, h1, h2⟩ <;> rcases h' with h' | ⟨_, h1', h2'⟩ <;> omega

theorem Run.giver (_R : I.Run P s cl r y H P') (j : ℕ) (hj : j < r) : (∃ i, i < r ∧ Gives cl r i j) ∨ (j = 0 ∧ ¬ cl) := by
  by_cases h0 : j = 0
  · by_cases hc : cl
    · exact Or.inl ⟨r - 1, by omega, Or.inr ⟨hc, by omega, h0⟩⟩
    · exact Or.inr ⟨h0, hc⟩
  · exact Or.inl ⟨j - 1, by omega, Or.inl ⟨by omega, hj⟩⟩

theorem Run.taker (_R : I.Run P s cl r y H P') (i : ℕ) (hi : i < r) : (∃ j, j < r ∧ Gives cl r i j) ∨ (i = r - 1 ∧ ¬ cl) := by
  by_cases h0 : i + 1 = r
  · by_cases hc : cl
    · exact Or.inl ⟨0, by omega, Or.inr ⟨hc, h0, rfl⟩⟩
    · exact Or.inr ⟨by omega, hc⟩
  · exact Or.inl ⟨i + 1, by omega, Or.inl ⟨rfl, by omega⟩⟩

/-- where a good that is received comes from -/
theorem Run.src (R : I.Run P s cl r y H P') (j : ℕ) (hj : j < r) (g : G) (hg : g ∈ H j) :
    g ∈ J P ∨ ∃ i, i < r ∧ Gives cl r i j ∧ g ∈ P (y i) := by
  rcases R.giver j hj with ⟨i, hi, h⟩ | ⟨rfl, hc⟩
  · by_cases hf : I.Frozen P (y i)
    · rw [(R.frz i j hi h hf).2] at hg; exact Or.inr ⟨i, hi, h, hg⟩
    · exact (mem_union.1 (R.free i j hi h hf hg)).symm.imp id fun h' => ⟨i, hi, h, h'⟩
  · exact Or.inl (R.first hc hg)

/-- a frozen agent of a run gives its good to an agent that receives it fully -/
theorem Run.frozen_gives (R : I.Run P s cl r y H P') (hP : I.Regular P) (hs : I.Succ P s) (i : ℕ) (hi : i < r) (g : G) (hg : P (y i) = {g})
    (hn : I.Needed P g) : ∃ j, j < r ∧ Gives cl r i j ∧ y j = s (y i) ∧ H j = {g} ∧ I.IsEdge (y j) (P (y j)) {g} ∧ P' (y j) = {g} := by
  have hf : I.Frozen P (y i) := ⟨g, hg, hn⟩
  obtain ⟨j, hj, h⟩ : ∃ j, j < r ∧ Gives cl r i j := (R.taker i hi).resolve_right fun h => R.last h.2 (h.1 ▸ hf)
  obtain ⟨e1, e2⟩ := R.frz i j hi h hf
  have hE := (hs _ g hg hn).1
  rw [← e1] at hE
  rw [hg] at e2
  refine ⟨j, hj, h, e1, e2, hE, ?_⟩
  rcases R.recv j hj with h' | h' | h'
  · exact h'.2.trans e2
  · exact absurd hE (h'.1.no_need g)
  · exact absurd hE ((h'.1.facts hP).2.1 g)

/-- the new base of an agent of the run: what it receives, and goods of its old base that nobody receives -/
theorem Run.base (R : I.Run P s cl r y H P') (hP : I.Regular P) (x : A) (g : G) (hg : g ∈ P' x) :
    (∃ j, j < r ∧ y j = x ∧ g ∈ H j) ∨ (g ∈ P x ∧ ∀ l, l < r → g ∉ H l) := by
  have key : g ∈ P x → (∀ j, j < r → y j = x → ∀ l, Gives cl r j l → g ∉ H l) → ∀ l, l < r → g ∉ H l := fun h1 h2 l hl h3 => by
    rcases R.src l hl g h3 with h | ⟨i, hi, h, h'⟩
    · exact (mem_J P g).1 h x h1
    · exact h2 i hi (I.unique_holder P hP.valid.toIsState h' h1) l h h3
  by_cases hx : ∃ j, j < r ∧ y j = x
  · obtain ⟨j, hj, rfl⟩ := hx
    rcases R.recv j hj with h | h | ⟨_, e, _, k, hk, hk', e'⟩
    · exact Or.inl ⟨j, hj, rfl, h.2 ▸ hg⟩
    · exact Or.inl ⟨j, hj, rfl, h.2.2 ▸ hg⟩
    · rw [e', mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact Or.inl ⟨j, hj, rfl, by rw [e]; exact mem_singleton_self _⟩
      · exact Or.inr ⟨hk, key hk fun j' hj' e' l h => by rw [R.inj j' j hj' hj e'] at h; exact hk' l h⟩
  · push Not at hx
    rw [R.out x hx] at hg
    exact Or.inr ⟨hg, key hg fun j hj e => absurd e (hx j hj)⟩

theorem Run.mem (R : I.Run P s cl r y H P') (x : A) (hx : P' x ≠ P x) : ∃ j, j < r ∧ y j = x := by
  by_contra h; push Not at h; exact hx (R.out x h)

/-- every agent of a run gets a new base -/
theorem Run.moves (R : I.Run P s cl r y H P') (hP : I.Regular P) (j : ℕ) (hj : j < r) : P' (y j) ≠ P (y j) := by
  intro e
  rcases R.recv j hj with h | h | ⟨hp, _, _, k, _, _, e'⟩
  · obtain ⟨g, hg⟩ := I.edge_nonempty _ _ _ h.1
    exact disjoint_left.1 (I.edge_disj _ h.1) hg (by rw [← e, h.2]; exact hg)
  · exact Falls.moves (I := I) (P := P) (P' := P') ⟨h.1, h.2.2 ▸ h.2.1⟩ e
  · have := (hp.facts hP).2.2.2.2
    exact (mem_sdiff.1 this).2 (by rw [← e, e']; exact mem_insert_self _ _)

/-- the first two parts of the proof of the lemma on runs -/
theorem Run.exchange (R : I.Run P s cl r y H P') (hP : I.Maximal P) (hs : I.Succ P s) : I.Exchange P P' := by
  have hR := hP.toRegular
  have e2 : ∀ x, P' x ≠ P x → I.Falls P P' x ∨ (I.Adm x (P' x) ∧ I.phi x (P x) ≤ I.phi x (P' x)) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := R.mem x hx
    rcases R.recv j hj with h | h | ⟨hp, _, _, k, hk, _, e'⟩
    · right; rw [h.2]
      refine ⟨I.edge_adm _ _ _ (hR.adm _) h.1, ?_⟩
      by_cases hk : I.KEdge (y j) (P (y j)) (H j)
      exacts [(I.P2K _ _ _ hk).ge, (I.P2 _ _ _ (hR.adm _) h.1 hk).le]
    · exact Or.inl ⟨h.1, h.2.2 ▸ h.2.1⟩
    · right; rw [e']
      have := I.pair_adm _ _ (hp.tab hR) k hk
      exact ⟨this.1, this.2.1⟩
  have ha : ∀ x, I.Adm x (P' x) := fun x => by
    by_cases e : P' x = P x
    · rw [e]; exact hR.adm x
    · rcases e2 x e with h | h
      · rcases h.2 with e' | e' <;> rw [e']
        exacts [I.adm_b x, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, rfl⟩))))]
      · exact h.1
  refine ⟨⟨fun x => I.adm_sub x (ha x), fun x x' hne => disjoint_left.2 fun g hg hg' => ?_⟩, ?_, e2, ?_, ?_⟩
  · rcases R.base hR x g hg with ⟨j, hj, e, h⟩ | ⟨h1, h2⟩ <;> rcases R.base hR x' g hg' with ⟨j', hj', e', h'⟩ | ⟨h1', h2'⟩
    · exact disjoint_left.1 (R.disj j j' hj hj' fun h => hne (by rw [← e, ← e', h])) h h'
    · exact h2' j hj h
    · exact h2 j' hj' h'
    · exact hne (I.unique_holder P hR.valid.toIsState h1 h1')
  · intro x g hg hn hx
    obtain ⟨i, hi, rfl⟩ := R.mem x hx
    obtain ⟨j, _, _, e, _, _, h⟩ := R.frozen_gives hR hs i hi g hg hn
    exact ⟨y j, h, fun hL => e ▸ (hs _ g hg hn).2 hL⟩
  · intro x hx h3
    obtain ⟨j, hj, rfl⟩ := R.mem x hx
    rcases R.recv j hj with h | h | ⟨_, _, _, k, _, _, e'⟩
    · rw [h.2] at h3 ⊢
      have hc := I.edge_card _ _ _ (hR.adm _) h.1
      refine ⟨hc, ?_⟩
      have lz : ∀ i, i < r → ¬ (I.Lazy P (y i) ∧ P' (y i) = {I.b (y i)}) := by
        rintro i hi ⟨hl, e⟩
        rcases R.recv i hi with h | h | h
        · have := (hl.edge _).1 h.1
          rw [← h.2, e] at this; exact I.ne_ab _ (singleton_injective this).symm
        · exact absurd hl.free (not_not_intro h.1.frozen)
        · exact h.1.2.2 hl
      rcases R.giver j hj with ⟨i, hi, hg⟩ | ⟨rfl, hcl⟩
      · have hf : I.Free P (y i) := fun hf => by
          have := hf.card; rw [(R.frz i j hi hg hf).2] at h3; omega
        exact ⟨y i, R.moves hR i hi, lz i hi, R.free i j hi hg hf, fun z T hz => R.r3 i j hi hg (by omega) z T hz,
          Or.inr fun T h1 h2 h3 => I.own_a P hP _ hf T h1 h3 h2⟩
      · exact ⟨y 0, R.moves hR 0 hj, lz 0 hj, (R.first hcl).trans subset_union_right, fun z T _ => R.r3o hcl z T,
          Or.inl ⟨R.first hcl, fun T => R.r3o hcl _ T⟩⟩
    · rw [h.2.2] at h3
      rcases h.2.1 with e | e <;> rw [e] at h3
      · simp at h3
      · rw [I.K_card _ h.1.1.1] at h3; omega
    · have := card_le_two (a := I.tq P (y j)) (b := k); rw [e'] at h3; omega
  · intro x hf hb z hss
    obtain ⟨j, hj, rfl⟩ := R.mem x hf.moves
    have h : I.RFall P P' (y j) (H j) := by
      rcases R.recv j hj with h | h | h
      · exfalso
        have h1 := h.1.2.1
        rw [← h.2, hb, hf.1.2.1, val_single, val_single] at h1
        have := I.hab (y j); omega
      · exact h
      · exact absurd h.1.free (not_not_intro hf.1.frozen)
    obtain ⟨h1, k, hk, h2⟩ := R.r4 j hj hf.1 (h.2.2.symm.trans hb)
    have hKc := I.K_card _ hf.1.1.1
    have hlt := card_lt_card hss
    by_cases hz : ∃ i, i < r ∧ y i = z
    · obtain ⟨i, hi, rfl⟩ := hz
      rcases R.recv i hi with h | h | ⟨_, _, _, k, _, _, e'⟩
      · exact h1 i hi (h.2 ▸ hss)
      · exact h1 i hi (h.2.2 ▸ hss)
      · have := card_le_two (a := I.tq P (y i)) (b := k); rw [e'] at hlt; omega
    · push Not at hz
      rw [R.out z hz] at hss hlt
      rcases h2 with h2 | ⟨o, ho, hc⟩
      · exact (mem_J P k).1 h2 z (hss.1 hk)
      · rw [I.unique_holder P hR.valid.toIsState ho (hss.1 hk)] at hc; omega

/-- an agent of a run rises only if it receives the good of a leader that falls, and then its `φ` was 0 -/
theorem Run.rise (R : I.Run P s cl r y H P') (hP : I.Maximal P) (hs : I.Succ P s) (x : A) (h : I.phi x (P x) < I.phi x (P' x)) :
    ∃ z, I.Falls P P' z ∧ P' x = {I.a z} ∧ 0 ≤ I.phi x (P x) := by
  have ne := fun h => hP.no_exchange I (R.exchange hP hs) x h
  by_contra hc
  push Not at hc
  refine ne (Or.inl ⟨h, fun z hz e => ne (Or.inr ⟨hc z hz e, z, hz, e⟩)⟩)

/-- a frozen agent of a run is a leader that falls -/
theorem Run.frozen_falls (R : I.Run P s cl r y H P') (hP : I.Maximal P) (hs : I.Succ P s) (i : ℕ) (hi : i < r) (hf : I.Frozen P (y i)) :
    I.Falls P P' (y i) := by
  obtain ⟨g, hg, hn⟩ := hf
  obtain ⟨j, hj, _, _, _, h1, h2⟩ := R.frozen_gives hP.toRegular hs i hi g hg hn
  have : I.phi (y j) (P (y j)) < I.phi (y j) (P' (y j)) := by
    rw [h2]
    refine I.P2 _ _ _ (hP.adm _) h1 ?_
    rintro ⟨hm, _, e⟩; exact I.K_ne_single _ hm.1 g e.symm
  obtain ⟨z, hz, e, _⟩ := R.rise hP hs _ this
  rw [h2] at e
  have : z = y i := I.unique_holder P hP.valid.toIsState (g := g) (by rw [hz.1.2.1, ← e]; exact mem_singleton_self g)
    (by rw [hg]; exact mem_singleton_self g)
  exact this ▸ hz

/-- the third part of the proof for an agent that receives fully -/
theorem Run.kind_full (R : I.Run P s cl r y H P') (hP : I.Maximal P) (hs : I.Succ P s) (j : ℕ) (hj : j < r) (h : I.RFull P P' (y j) (H j)) :
    I.Kind P cl r y H j := by
  have nb : P (y j) = {I.b (y j)} → I.Free P (y j) := fun e hf => by
    have := (R.frozen_falls hP hs j hj hf).1.2.1
    exact I.ne_ab _ (singleton_injective (this.symm.trans e))
  by_cases hk : I.KEdge (y j) (P (y j)) (H j)
  · exact Or.inr (Or.inr ⟨⟨hk.1, nb hk.2.1, hk.2.1⟩, hk.2.2⟩)
  · have h1 := I.P2 _ _ _ (hP.adm _) h.1 hk
    rw [← h.2] at h1
    obtain ⟨z, hz, e, h0⟩ := R.rise hP hs _ h1
    obtain ⟨i, hi, rfl⟩ := R.mem z hz.moves
    obtain ⟨_, _, u, hu, hau⟩ := id hz.1
    have hL : I.LowT P (I.a (y i)) := ⟨u, hu, hau⟩
    have hn : I.Needed P (I.a (y i)) := ⟨u, hau ▸ I.low_need P u hu⟩
    obtain ⟨j', hj', hg, e1, e2, _, _⟩ := R.frozen_gives hP.toRegular hs i hi _ hz.1.2.1 hn
    have ejj : j = j' := by
      by_contra hne
      exact disjoint_left.1 (R.disj j j' hj hj' hne) (show I.a (y i) ∈ H j by rw [← h.2, e]; exact mem_singleton_self _)
        (by rw [e2]; exact mem_singleton_self _)
    subst ejj
    have hl := (hs _ _ hz.1.2.1 hn).2 hL
    rw [← e1] at hl
    have h2 := (I.phi_low _ hl.1.1 _ (hP.adm (y j))).1.1 hl.1.2
    have h3 := (I.phi_low _ hl.1.1 _ (hP.adm (y j))).2.1 (by omega)
    refine Or.inr (Or.inl ⟨?_, by rw [e2, hl.2], i, hi, hg, hz.1, ?_⟩)
    · rcases h3 with h3 | h3
      exacts [Or.inl ⟨hl.1.1, nb h3, h3⟩, Or.inr ⟨hl.1.1, h3⟩]
    · rcases R.recv i hi with h' | h' | h'
      · exfalso
        have h4 := h'.1.2.1
        have := Falls.phi (I := I) hz
        have h5 : ¬ I.KEdge (y i) (P (y i)) (H i) := fun hk => I.ne_ab _ (singleton_injective (hz.1.2.1.symm.trans hk.2.1))
        have := I.P2 _ _ _ (hP.adm _) h'.1 h5
        rw [← h'.2] at this; omega
      · exact h'.2.1
      · exact absurd h'.1.free (not_not_intro hz.1.frozen)

/-- the last part of the proof: nobody receives half -/
theorem Run.no_half (R : I.Run P s cl r y H P') (hP : I.Maximal P) (hs : I.Succ P s) (j : ℕ) (hj : j < r) :
    I.RFull P P' (y j) (H j) ∨ I.RFall P P' (y j) (H j) := by
  classical
  by_contra hcon
  have hR := hP.toRegular
  -- an agent that receives half and not fully
  have half : ∀ j, j < r → ¬ I.RFull P P' (y j) (H j) → ¬ I.RFall P P' (y j) (H j) → I.Pair P (y j) ∧
      ∃ i, i < r ∧ Gives cl r i j ∧ I.E P (y j) = P (y i) := by
    intro j hj h1 h2
    obtain ⟨hp, _, ⟨i, hi, hg, hE⟩, k, hk, _, e'⟩ := ((R.recv j hj).resolve_left h1).resolve_left h2
    refine ⟨hp, i, hi, hg, ?_⟩
    have hL : I.Locked (y j) := by
      by_contra hL
      have h3 := (I.pair_adm _ _ (hp.tab hR) k hk).2.2 hL
      rw [show ({I.topE (y j) (P (y j)), k} : Finset G) = P' (y j) from e'.symm] at h3
      obtain ⟨z, _, e, _⟩ := R.rise hP hs _ h3
      have h4 : I.tq P (y j) ≠ k := fun h => (mem_sdiff.1 (hp.facts hR).2.2.2.2).2 (h ▸ hk)
      have := congrArg card (e'.symm.trans e)
      rw [card_pair h4] at this; simp at this
    have hd := (I.own_b P hP _ hp).2 hL
    have hsub : I.E P (y j) ⊆ P (y i) := fun g hg' => (mem_union.1 (hE hg')).resolve_right fun h => disjoint_left.1 hd hg' h
    refine eq_of_subset_of_card_le hsub ?_
    rw [(hp.facts hR).2.2.2.1]
    rcases R.recv i hi with h | h | h
    · rcases I.kinds_c P _ (I.live_of_edge P _ _ h.1) with h | h | h | h
      · rw [h.card]; omega
      · have := h.2; omega
      · exact h.card.le
      · exact (h.facts hR).1.le
    · rw [h.1.2.1]; simp
    · exact (h.1.facts hR).1.le
  let H' : ℕ → Finset G := fun j => if I.Pair P (y j) then I.E P (y j) else H j
  let P'' : State A G := fun x => if ∃ j, j < r ∧ y j = x ∧ I.Pair P x then I.E P x else P' x
  have h1' : ∀ j, I.Pair P (y j) → H' j = I.E P (y j) := fun j h => if_pos h
  have h2' : ∀ j, ¬ I.Pair P (y j) → H' j = H j := fun j h => if_neg h
  have p1 : ∀ j, j < r → I.Pair P (y j) → P'' (y j) = I.E P (y j) := fun j hj h => if_pos ⟨j, hj, rfl, h⟩
  have p2 : ∀ x, ¬ (∃ j, j < r ∧ y j = x ∧ I.Pair P x) → P'' x = P' x := fun x h => if_neg h
  -- the set of `j` is the old one, or it is the whole base of the giver
  have alt : ∀ j, j < r → H' j = H j ∨ (I.Pair P (y j) ∧ ∃ i, i < r ∧ Gives cl r i j ∧ H' j = P (y i) ∧ I.Free P (y i)) := by
    intro j hj
    by_cases hp : I.Pair P (y j)
    · by_cases hf : I.RFull P P' (y j) (H j)
      · left; rw [h1' j hp, ((hp.facts hR).2.2.1 _).1 hf.1]
      · obtain ⟨_, i, hi, hg, e⟩ := half j hj hf fun h => hp.free h.1.frozen
        refine Or.inr ⟨hp, i, hi, hg, by rw [h1' j hp, e], fun hfr => ?_⟩
        have := hfr.card; rw [← e, (hp.facts hR).2.2.2.1] at this; omega
    · exact Or.inl (h2' j hp)
  have c2 : ∀ j, j < r → H' j = H j ∨ (H' j).card = 2 := fun j hj => (alt j hj).imp id fun h => by
    rw [h1' j h.1]; exact (h.1.facts hR).2.2.2.1
  have src' : ∀ j, j < r → ∀ g ∈ H' j, g ∈ J P ∨ ∃ i, i < r ∧ Gives cl r i j ∧ g ∈ P (y i) := by
    intro j hj g hg
    rcases alt j hj with e | ⟨_, i, hi, hg', e, _⟩
    · exact R.src j hj g (e ▸ hg)
    · exact Or.inr ⟨i, hi, hg', e ▸ hg⟩
  have h0' : ¬ cl → H' 0 = H 0 := fun hc => (alt 0 R.pos).resolve_right fun ⟨_, i, _, hg, _⟩ => by
    rcases hg with h | h
    exacts [by omega, hc h.1]
  have disj' : ∀ i j, i < r → j < r → H' i ≠ H i → i ≠ j → Disjoint (H' i) (H' j) := fun i j hi hj hne hij =>
    disjoint_left.2 fun g hg hg' => by
      obtain ⟨_, k, hk, h1, h2, _⟩ := (alt i hi).resolve_left hne
      rw [h2] at hg
      rcases src' j hj g hg' with h | ⟨l, hl, h3, h4⟩
      · exact (mem_J P g).1 h _ hg
      · have := R.inj _ _ hk hl (I.unique_holder P hR.valid.toIsState hg h4)
        subst this
        rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> omega
  have R' : I.Run P s cl r y H' P'' := by
    refine ⟨R.pos, R.two, R.inj, fun x hx => ?_, fun hc => h0' hc ▸ R.first hc, R.last, fun i j hi hg hf => ?_, fun i j hi hg hf => ?_, fun i j hi hj hij => ?_,
      fun j hj => ?_, fun i j hi hg h3 => ?_, fun hc => h0' hc ▸ R.r3o hc, fun j hj hl e => ?_⟩
    · rw [p2 x fun ⟨j, hj, e, _⟩ => hx j hj e]; exact R.out x hx
    · have h := R.frz i j hi hg hf
      refine ⟨h.1, (h2' j fun hp => ?_).trans h.2⟩
      obtain ⟨g, hg', hn⟩ := hf
      exact (hp.facts hR).2.1 g (h.1 ▸ (hs _ g hg' hn).1)
    · rcases alt j (hg.lt.2 R.pos) with e | ⟨_, i', hi', hg', e, _⟩
      · rw [e]; exact R.free i j hi hg hf
      · rw [e, hg.left hg']; exact subset_union_left
    · by_cases h1 : H' i = H i
      · by_cases h2 : H' j = H j
        · rw [h1, h2]; exact R.disj i j hi hj hij
        · exact (disj' j i hj hi h2 hij.symm).symm
      · exact disj' i j hi hj h1 hij
    · by_cases hp : I.Pair P (y j)
      · left; rw [h1' j hp]; exact ⟨((hp.facts hR).2.2.1 _).2 rfl, p1 j hj hp⟩
      · have e := p2 (y j) fun ⟨_, _, _, h⟩ => hp h
        rw [h2' j hp]
        rcases R.recv j hj with h | h | h
        · exact Or.inl ⟨h.1, e.trans h.2⟩
        · exact Or.inr (Or.inl ⟨h.1, h.2.1, e.trans h.2.2⟩)
        · exact absurd h.1 hp
    · rcases c2 j (hg.lt.2 R.pos) with e | e
      · rw [e] at h3 ⊢; exact R.r3 i j hi hg h3
      · omega
    · have hnp : ¬ I.Pair P (y j) := fun hp => hp.free hl.frozen
      rw [h2' j hnp] at e
      obtain ⟨h1, h2⟩ := R.r4 j hj hl e
      refine ⟨fun i hi hss => ?_, h2⟩
      rcases c2 i hi with e' | e'
      · exact h1 i hi (e' ▸ hss)
      · have := card_lt_card hss; rw [I.K_card _ hl.1.1] at this; omega
  push Not at hcon
  obtain ⟨hp, _⟩ := half j hj hcon.1 hcon.2
  have hf := I.tab_facts _ _ (hp.tab hR)
  have h3 := (I.safe_gt _ _ _ (hR.adm (y j)) hp.2.1 (sdiff_subset : I.R (y j) \ P (y j) ⊆ _) hf.2.2.2.2.2.1).2
  rw [show I.R (y j) \ P (y j) = P'' (y j) from (p1 j hj hp).symm] at h3
  obtain ⟨z, _, e, _⟩ := R'.rise hP hs _ h3
  have := congrArg card ((p1 j hj hp).symm.trans e)
  rw [(hp.facts hR).2.2.2.1] at this; simp at this

/-- **runs**: the state after a run is regular, `Σ` stays, and every agent of the run is of one of the three kinds. It has as its new base
exactly the set that it receives. -/
theorem Run.main (R : I.Run P s cl r y H P') (hP : I.Maximal P) (hs : I.Succ P s) :
    I.Regular P' ∧ I.Sig P' = I.Sig P ∧ ∀ j, j < r → I.Kind P cl r y H j ∧ P' (y j) = H j := by
  have X := R.exchange hP hs
  have h1 := X.regular hP.toRegular
  refine ⟨h1, le_antisymm (hP.max _ h1) (X.sig_le hP.toRegular), fun j hj => ?_⟩
  rcases R.no_half hP hs j hj with h | h
  · exact ⟨R.kind_full hP hs j hj h, h.2⟩
  · exact ⟨Or.inl ⟨h.1, h.2.1⟩, h.2.2⟩

/-- in particular, no pair agent is in a run -/
theorem Run.no_pair (R : I.Run P s cl r y H P') (hP : I.Maximal P) (hs : I.Succ P s) (j : ℕ) (hj : j < r) : ¬ I.Pair P (y j) := fun hp => by
  rcases ((R.main hP hs).2.2 j hj).1 with h | ⟨h | h, _⟩ | h
  · exact hp.free h.1.frozen
  · have := h.small.2; have := hp.1; omega
  · exact hp.2.2 h
  · have := h.1.small.2; have := hp.1; omega

/-- in particular, an edge with at least two goods is only received by a soft agent `x`, and it is `K_x` -/
theorem Run.two_goods (R : I.Run P s cl r y H P') (hP : I.Maximal P) (hs : I.Succ P s) (j : ℕ) (hj : j < r)
    (hE : I.IsEdge (y j) (P (y j)) (H j)) (h2 : 2 ≤ (H j).card) : I.Soft P (y j) ∧ H j = I.K (y j) := by
  rcases ((R.main hP hs).2.2 j hj).1 with ⟨h, e⟩ | ⟨_, e, _⟩ | h
  · exfalso
    have h1 := hE.2.1
    have h3 := I.phi_mild (y j) h.1
    have h4 := I.bK (y j) h.1 _ e
    rw [h.2.1, val_single] at h1; omega
  · rw [e] at h2; simp at h2
  · exact h
end

end Core
end EFX.K4
