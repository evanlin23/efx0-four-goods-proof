import Lean4k.Exchanges.Exchange
/-! # Exchanges: own improvement, successors of frozen agents, hard edges in J -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem Falls.frozen {I : Core A G} {P P' : State A G} {y : A} (h : I.Falls P P' y) : I.Frozen P y := by
  obtain ⟨hz, ⟨i, hi, ha⟩, _⟩ := h
  exact ⟨I.a y, hz.2, i, ha ▸ I.need_a i _ hi.2⟩

theorem Falls.moves {I : Core A G} {P P' : State A G} {y : A} (h : I.Falls P P' y) : P' y ≠ P y := fun e => by
  obtain ⟨hz, _, hn⟩ := h
  rw [e, hz.2] at hn
  rcases hn with e' | e'
  · exact I.ne_ab y (singleton_injective e')
  · exact I.K_ne_single y hz.1.1 _ e'.symm

theorem Falls.phi {I : Core A G} {P P' : State A G} {y : A} (h : I.Falls P P' y) : I.phi y (P' y) < I.phi y (P y) := by
  have hm := I.phi_mild y h.1.1
  rw [h.1.2]; rcases h.2.2 with e | e <;> rw [e] <;> omega

/-- an exchange among free agents in which nobody loses φ, somebody gains, and all new bases have at most two goods -/
theorem Maximal.no_free_exchange {P P' : State A G} (hP : I.Maximal P) (st : I.IsState P') (hf : ∀ i, P' i ≠ P i → I.Free P i)
    (hl : ∀ i, I.Lazy P i → P' i ≠ {I.b i}) (ha : ∀ i, I.Adm i (P' i)) (h : ∀ i, I.phi i (P i) ≤ I.phi i (P' i))
    (hc : ∀ i, P' i ≠ P i → (P' i).card ≤ 2) (x : A) (hx : I.phi x (P x) < I.phi x (P' x)) : False := by
  have nf : ∀ y, ¬ I.Falls P P' y := fun y hy => hf y hy.moves hy.frozen
  exact hP.no_exchange I ⟨st, fun y g h1 h2 h3 => absurd ⟨g, h1, h2⟩ (hf y h3), fun y _ => Or.inr ⟨ha y, h y, fun h' => hl y h'.1 h'.2⟩,
    fun y h1 h2 => by have := hc y h1; omega, fun y hy => absurd hy (nf y)⟩ x hx fun y hy => absurd hy (nf y)

/-- **own improvement**: a free agent has no better pair in `B_x ∪ J` -/
theorem own_improvement (P : State A G) (hP : I.Maximal P) (x : A) (hx : I.Free P x) (T : Finset G) (ha : I.Adm x T) (hc : T.card ≤ 2)
    (hT : T ⊆ P x ∪ J P) : I.phi x T ≤ I.phi x (P x) := by
  by_contra hcon
  push Not at hcon
  set P' : State A G := Function.update P x T with hP'
  have ex : P' x = T := Function.update_self _ _ _
  have ne : ∀ i, i ≠ x → P' i = P i := fun i hi => Function.update_of_ne hi _ _
  have mv : ∀ i, P' i ≠ P i → i = x := fun i hi => by by_contra h; exact hi (ne i h)
  have hTd : ∀ j, j ≠ x → Disjoint T (P j) := fun j hj => disjoint_left.2 fun g hg hgj => by
    rcases mem_union.1 (hT hg) with h | h
    · exact disjoint_left.1 (hP.valid.disj j x hj) hgj h
    · exact (mem_J P g).1 h j hgj
  have adm' : ∀ i, I.Adm i (P' i) := fun i => by
    by_cases hi : i = x
    · subst hi; rwa [ex]
    · rw [ne i hi]; exact hP.adm i
  refine hP.no_free_exchange I ⟨fun i => I.adm_sub i (adm' i), fun i j hij => ?_⟩ (fun i hi => mv i hi ▸ hx) (fun i hi e => ?_) adm'
    (fun i => ?_) (fun i hi => ?_) x (by rwa [ex])
  · by_cases hi : i = x
    · subst hi; rw [ex, ne j hij.symm]; exact hTd j hij.symm
    · by_cases hj : j = x
      · subst hj; rw [ex, ne i hi]; exact (hTd i hi).symm
      · rw [ne i hi, ne j hj]; exact hP.valid.disj i j hij
  · have hm := I.phi_mild i hi.1
    by_cases h : i = x
    · subst h; rw [← ex, e, hi.2] at hcon; omega
    · rw [ne i h, hi.2] at e; exact I.K_ne_single i hi.1.1 _ e
  · by_cases hi : i = x
    · subst hi; rw [ex]; exact hcon.le
    · rw [ne i hi]
  · rw [mv i hi, ex]; exact hc

/-- (E3) for a claim on a free agent that moves -/
theorem Maximal.claim {P : State A G} (hP : I.Maximal P) (P' : State A G) (y o x : A) (hc : I.Claim P o x (P' y)) (ho : I.Free P o)
    (hm : P' o ≠ P o) : (P' y).card ≤ 3 ∧ ∃ o, P' o ≠ P o ∧ P' y ⊆ P o ∪ J P ∧
    (∀ x T, x ≠ o → I.IsEdge x (P x) T → ¬ T ⊂ P' y) ∧
    ((P' y ⊆ J P ∧ ∀ T, I.IsEdge o (P o) T → ¬ T ⊂ P' y) ∨
      ∀ T, I.Adm o T → T.card ≤ 2 → T ⊆ P o ∪ J P → I.phi o T ≤ I.phi o (P o)) := by
  refine ⟨I.edge_card _ _ _ (hP.adm x) hc.2.1, o, hm, hc.2.2.1, hc.2.2.2, Or.inr fun T h1 h2 h3 => I.own_improvement P hP o ho T h1 h2 h3⟩

/-! ### Frozen agents -/

/-- `s` is a successor map: from a frozen agent it goes to an agent that needs its good, if possible to a low agent with this top, and
if possible to a member of `U` -/
def Succ (P : State A G) (nx : A → A) : Prop := ∀ y g, P y = {g} → I.Needed P g → I.IsEdge (nx y) (P (nx y)) {g} ∧
    (I.LowT P g → I.Low P (nx y) ∧ I.a (nx y) = g) ∧ (I.UT P g → I.InU P (nx y) ∧ I.a (nx y) = g)

theorem exists_succ (P : State A G) : ∃ nx, I.Succ P nx := by
  classical
  have : ∀ y, ∃ x, ∀ g, P y = {g} → I.Needed P g → I.IsEdge x (P x) {g} ∧
      (I.LowT P g → I.Low P x ∧ I.a x = g) ∧ (I.UT P g → I.InU P x ∧ I.a x = g) := by
    intro y
    by_cases hf : ∃ g, P y = {g} ∧ I.Needed P g
    swap
    · exact ⟨y, fun g h h' => absurd ⟨g, h, h'⟩ hf⟩
    obtain ⟨g, hg, hn⟩ := hf
    have huniq : ∀ g', P y = {g'} → g' = g := fun g' h => singleton_injective (h.symm.trans hg)
    by_cases hU : I.UT P g
    · obtain ⟨u, hu, ha⟩ := hU
      have hl := (I.inU_facts P u hu).2.2.1
      refine ⟨u, fun g' h _ => ?_⟩
      rw [huniq g' h, ← ha]
      exact ⟨I.need_a u _ hl.2, fun _ => ⟨hl, rfl⟩, fun _ => ⟨hu, rfl⟩⟩
    · by_cases hL : I.LowT P g
      · obtain ⟨u, hu, ha⟩ := hL
        refine ⟨u, fun g' h _ => ?_⟩
        rw [huniq g' h]
        exact ⟨ha ▸ I.need_a u _ hu.2, fun _ => ⟨hu, ha⟩, fun h => absurd h hU⟩
      · obtain ⟨x, hx⟩ := hn
        refine ⟨x, fun g' h _ => ?_⟩
        rw [huniq g' h]
        exact ⟨hx, fun h => absurd h hL, fun h => absurd h hU⟩
  exact ⟨fun y => (this y).choose, fun y => (this y).choose_spec⟩

/-- Passing on the bases of a set `W` of frozen agents along `nx` is impossible at a maximal state. Every member of `W` gets the base of
another member, except possibly `x₁`, which then gets an edge `T₀ ⊆ J` that strictly contains no edge. -/
theorem shift_false (P : State A G) (hP : I.Maximal P) (nx : A → A)
    (hn : ∀ y g, P y = {g} → I.Needed P g → I.IsEdge (nx y) (P (nx y)) {g} ∧ (I.LowT P g → I.Low P (nx y) ∧ I.a (nx y) = g))
    (W : Finset A) (hW : ∀ x ∈ W, I.Frozen P x) (hinj : ∀ x ∈ W, ∀ y ∈ W, nx x = nx y → x = y)
    (hout : ∀ x ∈ W, nx x ∈ W ∨ I.Free P (nx x)) (x₁ : A) (hin : ∀ x ∈ W, x = x₁ ∨ ∃ y ∈ W, nx y = x)
    (h1 : x₁ ∈ W ∨ I.Free P x₁) (T₀ : Finset G)
    (hT : (¬ ∃ y ∈ W, nx y = x₁) → I.Hard P x₁ T₀ ∧ T₀ ⊆ J P ∧ ∀ j T, I.IsEdge j (P j) T → ¬ T ⊂ T₀)
    (hne : W.Nonempty ∨ ¬ ∃ y ∈ W, nx y = x₁) : False := by
  classical
  let P' : State A G := fun y => if h : ∃ x ∈ W, nx x = y then P h.choose else if y = x₁ then T₀ else P y
  have e1 : ∀ x ∈ W, P' (nx x) = P x := by
    intro x hx
    have h : ∃ x' ∈ W, nx x' = nx x := ⟨x, hx, rfl⟩
    simp only [P', dif_pos h]
    rw [hinj _ h.choose_spec.1 x hx h.choose_spec.2]
  have e2 : (¬ ∃ x ∈ W, nx x = x₁) → P' x₁ = T₀ := fun h => by simp only [P', dif_neg h, if_true]
  have e3 : ∀ y, (¬ ∃ x ∈ W, nx x = y) → y ≠ x₁ → P' y = P y := fun y h h' => by simp only [P', dif_neg h, if_neg h']
  -- the three kinds of agents
  have cases : ∀ y, (∃ x ∈ W, nx x = y ∧ P' y = P x) ∨ (y = x₁ ∧ (¬ ∃ x ∈ W, nx x = x₁) ∧ P' y = T₀) ∨
      ((¬ ∃ x ∈ W, nx x = y) ∧ y ≠ x₁ ∧ P' y = P y) := by
    intro y
    by_cases h : ∃ x ∈ W, nx x = y
    · obtain ⟨x, hx, rfl⟩ := h; exact Or.inl ⟨x, hx, rfl, e1 x hx⟩
    · by_cases h' : y = x₁
      · subst h'; exact Or.inr (Or.inl ⟨rfl, h, e2 h⟩)
      · exact Or.inr (Or.inr ⟨h, h', e3 y h h'⟩)
  have edgeW : ∀ x ∈ W, I.IsEdge (nx x) (P (nx x)) (P x) ∧ I.phi (nx x) (P (nx x)) < I.phi (nx x) (P x) := by
    intro x hx
    obtain ⟨g, hg, hneed⟩ := hW x hx
    have hE := (hn x g hg hneed).1
    rw [hg]
    refine ⟨hE, I.P2 _ _ _ (hP.adm _) hE ?_⟩
    rintro ⟨hm, _, h⟩; exact I.K_ne_single _ hm.1 g h.symm
  -- frozen agents outside W do not move
  have frz : ∀ y, I.Frozen P y → y ∉ W → P' y = P y := by
    intro y hy hyW
    refine e3 y ?_ ?_
    · rintro ⟨x, hx, rfl⟩; exact (hout x hx).elim hyW (fun h => h hy)
    · rintro rfl; exact h1.elim hyW (fun h => h hy)
  have adm' : ∀ y, I.Adm y (P' y) := by
    intro y
    rcases cases y with ⟨x, hx, rfl, e⟩ | ⟨rfl, h, e⟩ | ⟨_, _, e⟩ <;> rw [e]
    · exact I.edge_adm _ _ _ (hP.adm _) (edgeW x hx).1
    · exact I.edge_adm _ _ _ (hP.adm _) (hT h).1.1
    · exact hP.adm y
  have phi' : ∀ y, I.phi y (P y) ≤ I.phi y (P' y) := by
    intro y
    rcases cases y with ⟨x, hx, rfl, e⟩ | ⟨rfl, h, e⟩ | ⟨_, _, e⟩ <;> rw [e]
    · exact (edgeW x hx).2.le
    · by_cases hk : I.KEdge y (P y) T₀
      · exact (I.P2K y _ _ hk).ge
      · exact (I.P2 y _ _ (hP.adm y) (hT h).1.1 hk).le
  have hdisJ : ∀ S : Finset G, S ⊆ J P → ∀ y, Disjoint S (P y) := fun S hS y =>
    disjoint_left.2 fun g hg => (mem_J P g).1 (hS hg) y
  have hdis : ∀ y y', y ≠ y' → Disjoint (P' y) (P' y') := by
    have key : ∀ x ∈ W, ∀ y, (¬ ∃ x' ∈ W, nx x' = y) → y ≠ x₁ → x ≠ y := by
      rintro x hx y h1 h2 rfl; exact (hin x hx).elim h2 h1
    intro y y' hyy
    rcases cases y with ⟨x, hx, rfl, e⟩ | ⟨rfl, h, e⟩ | ⟨h, h', e⟩ <;>
      rcases cases y' with ⟨x', hx', rfl, e'⟩ | ⟨rfl, k, e'⟩ | ⟨k, k', e'⟩ <;>
      first | exact absurd rfl hyy | rw [e, e']
    · exact hP.valid.disj x x' (fun h => hyy (by rw [h]))
    · exact (hdisJ _ (hT k).2.1 x).symm
    · exact hP.valid.disj x y' (key x hx y' k k')
    · exact hdisJ _ (hT h).2.1 x'
    · exact hdisJ _ (hT h).2.1 y'
    · exact hP.valid.disj y x' (key x' hx' y h h').symm
    · exact (hdisJ _ (hT k).2.1 y).symm
    · exact hP.valid.disj y y' hyy
  have hstrict : ∃ y, I.phi y (P y) < I.phi y (P' y) := by
    by_cases hWne : W.Nonempty
    · obtain ⟨x, hx⟩ := hWne
      exact ⟨nx x, by rw [e1 x hx]; exact (edgeW x hx).2⟩
    · have h := hne.resolve_left hWne
      have hx : I.Free P x₁ := h1.resolve_left fun h => hWne ⟨_, h⟩
      refine ⟨x₁, ?_⟩
      rw [e2 h]
      refine I.P2 x₁ _ _ (hP.adm x₁) (hT h).1.1 fun hk => (hT h).1.2 ⟨⟨hk.1, hx, hk.2.1⟩, hk.2.2⟩
  obtain ⟨y, hy⟩ := hstrict
  have nf : ∀ y, ¬ I.Falls P P' y := fun y hy => by have := hy.phi; have := phi' y; omega
  refine hP.no_exchange I ⟨⟨fun i => I.adm_sub i (adm' i), hdis⟩, fun z g h1' h2 h3 => ?_, fun y _ => Or.inr ⟨adm' y, phi' y, ?_⟩,
    fun i hi h3 => ?_, fun y hy => absurd hy (nf y)⟩ y hy fun y hy => absurd hy (nf y)
  · have hzW : z ∈ W := by by_contra hc; exact h3 (frz z ⟨g, h1', h2⟩ hc)
    exact ⟨nx z, by rw [e1 z hzW, h1'], fun hl => ((hn z g h1' h2).2 hl)⟩
  · rintro ⟨hl, e⟩
    rcases cases y with ⟨x, hx, rfl, e'⟩ | ⟨rfl, h, e'⟩ | ⟨_, _, e'⟩
    · have := (edgeW x hx).2
      rw [← e', e, (I.phi_mild _ hl.1).2.1, hl.2, (I.phi_mild _ hl.1).2.2] at this; omega
    · have := (hT h).1.1
      rw [← e', e, hl.2] at this
      exact I.ne_ab _ (singleton_injective ((I.edge_lazy _ hl.1 _).1 this)).symm
    · rw [e', hl.2] at e; exact I.K_ne_single _ hl.1.1 _ e
  · rcases cases i with ⟨x, hx, rfl, e⟩ | ⟨rfl, h, e⟩ | ⟨_, _, e⟩
    · obtain ⟨g', hg', _⟩ := hW x hx
      rw [e, hg'] at h3; simp at h3
    · have := hT h
      refine ⟨by rw [e]; exact I.edge_card _ _ _ (hP.adm i) this.1.1, i, hi, ?_, ?_, Or.inl ⟨?_, ?_⟩⟩ <;> rw [e]
      exacts [this.2.1.trans subset_union_right, fun j T _ => this.2.2 j T, this.2.1, this.2.2 i]
    · exact absurd e hi

/-- **frozen agents**: going from a frozen agent to its successor never repeats an agent -/
theorem no_frozen_cycle (P : State A G) (hP : I.Maximal P) (nx : A → A)
    (hn : ∀ y g, P y = {g} → I.Needed P g → I.IsEdge (nx y) (P (nx y)) {g} ∧ (I.LowT P g → I.Low P (nx y) ∧ I.a (nx y) = g))
    (x : A) (k : ℕ) (hk : 0 < k) (hf : ∀ l, l < k → I.Frozen P (nx^[l] x)) : nx^[k] x ≠ x := by
  intro hcyc
  set W : Finset A := (range k).image fun l => nx^[l] x with hWdef
  have mem : ∀ l, l < k → nx^[l] x ∈ W := fun l hl => mem_image.2 ⟨l, mem_range.2 hl, rfl⟩
  have hmaps : ∀ y ∈ W, nx y ∈ W := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    rw [mem_range] at hl
    rw [← Function.iterate_succ_apply' nx l x]
    by_cases h : l + 1 = k
    · rw [Nat.succ_eq_add_one, h, hcyc]; exact mem 0 hk
    · exact mem (l+1) (by omega)
  have hsurj : ∀ y ∈ W, ∃ z ∈ W, nx z = y := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    rw [mem_range] at hl
    cases l with
    | zero =>
      refine ⟨_, mem (k-1) (by omega), ?_⟩
      rw [← Function.iterate_succ_apply' nx (k-1) x, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]; exact hcyc
    | succ l => exact ⟨_, mem l (by omega), (Function.iterate_succ_apply' nx l x).symm⟩
  have hinj : ∀ y ∈ W, ∀ z ∈ W, nx y = nx z → y = z := by
    have : Set.InjOn nx (W : Set A) := by
      refine Finset.injOn_of_surjOn_of_card_le nx (t := W) (fun y hy => hmaps y hy) (fun y hy => ?_) (le_refl _)
      obtain ⟨z, hz, e⟩ := hsurj y hy; exact ⟨z, hz, e⟩
    exact fun y hy z hz e => this hy hz e
  refine I.shift_false P hP nx hn W (fun y hy => ?_) hinj (fun y hy => Or.inl (hmaps y hy)) x (fun y hy => Or.inr (hsurj y hy))
    (Or.inl (mem 0 hk)) ∅ (fun h => absurd (hsurj x (mem 0 hk)) h) (Or.inl ⟨x, mem 0 hk⟩)
  obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
  exact hf l (mem_range.1 hl)

/-- the walk of frozen agents from `x` ends at a free agent, and its agents are different -/
theorem frozen_walk (P : State A G) (hP : I.Maximal P) (nx : A → A)
    (hn : ∀ y g, P y = {g} → I.Needed P g → I.IsEdge (nx y) (P (nx y)) {g} ∧ (I.LowT P g → I.Low P (nx y) ∧ I.a (nx y) = g))
    (x : A) : ∃ r, (∀ l, l < r → I.Frozen P (nx^[l] x)) ∧ I.Free P (nx^[r] x) ∧ ∀ i j, i ≤ r → j ≤ r → nx^[i] x = nx^[j] x → i = j := by
  classical
  have shiftit : ∀ i j, i < j → (∀ l, l < j → I.Frozen P (nx^[l] x)) → nx^[i] x ≠ nx^[j] x := by
    intro i j hij hf he
    refine I.no_frozen_cycle P hP nx hn (nx^[i] x) (j - i) (by omega) (fun l hl => ?_) ?_
    · rw [← Function.iterate_add_apply]; exact hf _ (by omega)
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]; exact he.symm
  have hex : ∃ r, I.Free P (nx^[r] x) := by
    by_contra hall
    have hall' : ∀ r, I.Frozen P (nx^[r] x) := fun r => by by_contra h; exact hall ⟨r, h⟩
    obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite fun k : ℕ => nx^[k] x
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · exact shiftit i j h (fun l _ => hall' l) he
    · exact shiftit j i h (fun l _ => hall' l) he.symm
  refine ⟨Nat.find hex, fun l hl => by by_contra h; exact Nat.find_min hex hl h, Nat.find_spec hex, fun i j hi hj he => ?_⟩
  have hfr : ∀ l, l < Nat.find hex → I.Frozen P (nx^[l] x) := fun l hl => by by_contra h; exact Nat.find_min hex hl h
  rcases lt_trichotomy i j with h | h | h
  · exact absurd he (shiftit i j h fun l hl => hfr l (by omega))
  · exact h
  · exact absurd he.symm (shiftit j i h fun l hl => hfr l (by omega))

/-- **hard edges in J** -/
theorem hard_in_J (P : State A G) (hP : I.Maximal P) (x : A) (T : Finset G) (h : I.Hard P x T) (hT : T ⊆ J P) :
    ∃ j, I.Soft P j ∧ I.K j ⊂ T := by
  classical
  -- a smallest edge inside T
  have hne : (T.powerset.filter fun T' => ∃ y, I.IsEdge y (P y) T').Nonempty := ⟨T, by simp; exact ⟨x, h.1⟩⟩
  obtain ⟨T₀, hT₀, hmin⟩ := exists_min_image _ card hne
  simp only [mem_filter, mem_powerset] at hT₀ hmin
  have hmin' : ∀ j T', I.IsEdge j (P j) T' → ¬ T' ⊂ T₀ := fun j T' hE hss => by
    have := hmin T' ⟨hss.1.trans hT₀.1, j, hE⟩; have := card_lt_card hss; omega
  by_cases hh : ∃ x₁, I.Hard P x₁ T₀
  swap
  · obtain ⟨y, hy⟩ := hT₀.2
    have : I.Soft P y ∧ T₀ = I.K y := by by_contra hc; exact hh ⟨y, hy, hc⟩
    refine ⟨y, this.1, ?_⟩
    rw [← this.2]
    refine lt_of_le_of_ne hT₀.1 fun e => hh ⟨x, by rw [e]; exact h⟩
  exfalso
  obtain ⟨x₁, hx₁⟩ := hh
  obtain ⟨nx, hnx⟩ := I.exists_succ P
  have hn : ∀ y g, P y = {g} → I.Needed P g → I.IsEdge (nx y) (P (nx y)) {g} ∧ (I.LowT P g → I.Low P (nx y) ∧ I.a (nx y) = g) :=
    fun y g h h' => ⟨(hnx y g h h').1, (hnx y g h h').2.1⟩
  obtain ⟨r, hfr, hend, hdist⟩ := I.frozen_walk P hP nx hn x₁
  have hno : ¬ ∃ y ∈ (range r).image (fun l => nx^[l] x₁), nx y = x₁ := by
    rintro ⟨y, hy, he⟩
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    rw [mem_range] at hl
    rw [← Function.iterate_succ_apply' nx l x₁] at he
    have := hdist (l+1) 0 (by omega) (by omega) he; omega
  refine I.shift_false P hP nx hn ((range r).image fun l => nx^[l] x₁) (fun y hy => ?_) (fun y hy z hz he => ?_) (fun y hy => ?_) x₁
    (fun y hy => ?_) ?_ T₀ (fun _ => ⟨hx₁, hT₀.1.trans hT, hmin'⟩) (Or.inr hno)
  · obtain ⟨l, hl, rfl⟩ := mem_image.1 hy; exact hfr l (mem_range.1 hl)
  · obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    obtain ⟨l', hl', rfl⟩ := mem_image.1 hz
    rw [mem_range] at hl hl'
    rw [← Function.iterate_succ_apply' nx l x₁, ← Function.iterate_succ_apply' nx l' x₁] at he
    have := hdist (l+1) (l'+1) (by omega) (by omega) he
    have : l = l' := by omega
    rw [this]
  · obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    rw [mem_range] at hl
    rw [← Function.iterate_succ_apply' nx l x₁]
    by_cases h' : l + 1 = r
    · rw [Nat.succ_eq_add_one, h']; exact Or.inr hend
    · exact Or.inl (mem_image.2 ⟨l+1, mem_range.2 (by omega), rfl⟩)
  · obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    rw [mem_range] at hl
    cases l with
    | zero => exact Or.inl rfl
    | succ l => exact Or.inr ⟨_, mem_image.2 ⟨l, mem_range.2 (by omega), rfl⟩, (Function.iterate_succ_apply' nx l x₁).symm⟩
  · by_cases h' : r = 0
    · subst h'; exact Or.inr hend
    · exact Or.inl (mem_image.2 ⟨0, mem_range.2 (by omega), rfl⟩)


end Core
end EFX.K4
