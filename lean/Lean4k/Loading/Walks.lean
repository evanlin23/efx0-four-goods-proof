import Lean4k.Loading.Defs
/-! # Loading: gifts along walks (Lemma 6.4) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable {I : Core A G} {P : State A G} {C : A → Option (A × G)} {s : A → A} {l : Ld A G}

theorem Full.kind (hC : I.CSys P C) {m : A} (h : I.Full P C m) : I.Lazy P m ∨ I.Pair P m := by
  cases h with
  | com _ h =>
    obtain ⟨⟨x, e⟩, h⟩ := Option.ne_none_iff_exists'.1 h
    exact (hC.com m x e h).1
  | base _ x h => exact h

theorem Leader.not_pair {w : A} (h : I.Leader P w) : ¬ I.Pair P w := fun h' => h'.free h.frozen
theorem Leader.tm_eq {w : A} (h : I.Leader P w) : I.tm P w = I.b w := if_neg h.not_pair
theorem Pair.tm_eq {w : A} (h : I.Pair P w) : I.tm P w = I.tq P w := if_pos h
theorem Leader.not_edge {w : A} (h : I.Leader P w) (T : Finset G) (hT : T = {I.b w} ∨ T = I.K w) : ¬ I.IsEdge w (P w) T := fun hE => by
  have h1 := hE.2.1
  have h4 := I.bK w h.1 _ hT
  rw [h.2.1, val_single] at h1; omega

/-- what the edge of a leader contains -/
theorem Leader.edge_mem {w : A} (h : I.Leader P w) (T : Finset G) (hE : I.IsEdge w (P w) T) : I.b w ∈ T ∧ ∃ k ∈ I.K w, k ∈ T := by
  rw [h.2.1] at hE
  obtain ⟨h1, k, hk⟩ := ((I.edges_a w).2.2.2.2 h.1).2 T hE
  exact ⟨h1, k, (mem_inter.1 hk).2, (mem_inter.1 hk).1⟩

theorem Load.free (L : I.Load P C l) (m : A) (h : m ∈ l.L) : I.Free P m := by
  rcases L.kind m h with h | h | h
  exacts [h.1, h.free, h.free]

theorem Load.card2 (L : I.Load P C l) (hP : I.Regular P) (m : A) (h : m ∈ l.L) : (P m).card ≤ 2 := by
  rcases L.kind m h with h | h | h
  exacts [h.2.trans one_le_two, h.card.le, (h.facts hP).1.le]

theorem nx_load {m : A} (h : m ∈ l.L) : nx s l m = l.ex m := if_pos h
theorem Load.nx_frozen (L : I.Load P C l) {m : A} (h : I.Frozen P m) : nx s l m = s m := if_neg fun h' => L.free m h' h
theorem Load.gift_frozen (L : I.Load P C l) {m : A} (h : I.Frozen P m) : I.gift P l m = P m := by
  have h1 : m ∉ l.L := fun h' => L.free m h' h
  unfold gift; rw [if_neg fun h' => h1 (L.rel h'), if_neg h1]
theorem gift_rel {m : A} (h : m ∈ l.R) : I.gift P l m = {I.tm P (l.ex m)} := if_pos h
theorem gift_load {m : A} (h : m ∈ l.L) (h' : m ∉ l.R) : I.gift P l m = l.T m := by unfold gift; rw [if_neg h', if_pos h]

/-- an edge that a loaded agent gives has at least two goods -/
theorem Load.two (L : I.Load P C l) (hP : I.Regular P) (m : A) (h : m ∈ l.L) : 2 ≤ (l.T m).card :=
  I.two_goods P hP.valid m (L.free m h) _ _ (L.edge m h) (L.sub m h)

/-- a gift comes from the base of the giver and from its cost -/
theorem Load.gift_sub (L : I.Load P C l) (y : A) (h : I.Act P l y) (g : G) (hg : g ∈ I.gift P l y) :
    g ∈ P y ∨ (g ∈ J P ∧ y ∈ l.L ∧ y ∉ l.R ∧ g ∈ l.T y) := by
  rcases h with h | h
  · by_cases hR : y ∈ l.R
    · rw [gift_rel hR, mem_singleton] at hg
      exact Or.inl (hg ▸ (L.rels y hR).2.1)
    · rw [gift_load h hR] at hg
      exact (mem_union.1 (L.sub y h hg)).imp id fun h' => ⟨h', h, hR, hg⟩
  · rw [L.gift_frozen h] at hg; exact Or.inl hg

theorem Load.gift_disj (L : I.Load P C l) (hP : I.Regular P) (y y' : A) (h : I.Act P l y) (h' : I.Act P l y') (hne : y ≠ y') :
    Disjoint (I.gift P l y) (I.gift P l y') := disjoint_left.2 fun g hg hg' => by
  rcases L.gift_sub y h g hg with h1 | ⟨h1, h2, h3, h4⟩ <;> rcases L.gift_sub y' h' g hg' with h1' | ⟨h1', h2', h3', h4'⟩
  · exact hne (I.unique_holder P hP.valid.toIsState h1 h1')
  · exact (mem_J P g).1 h1' _ h1
  · exact (mem_J P g).1 h1 _ h1'
  · exact disjoint_left.1 (L.cost y h2 y' h2' h3 h3' hne) (mem_inter.2 ⟨h4, h1⟩) (mem_inter.2 ⟨h4', h1'⟩)

/-- the sets that are received in a run along a walk whose first agent receives `B` -/
noncomputable def wH (I : Core A G) (P : State A G) (s : A → A) (l : Ld A G) (x : A) (B : Finset G) (i : ℕ) : Finset G :=
  if i = 0 then B else I.gift P l ((nx s l)^[i - 1] x)

theorem wH_succ (x : A) (B : Finset G) (i : ℕ) : wH I P s l x B (i + 1) = I.gift P l ((nx s l)^[i] x) := by simp [wH]

/-- **gifts along walks**. The agents `y i = nx^[i] x` for `i < r` are different, and each one but the last is loaded or frozen. The first one
receives `B`, from the last one if `cl`, and from `J` otherwise. -/
theorem Load.run (L : I.Load P C l) (hP : I.Maximal P) (hs : I.Succ P s) (x : A) (r : ℕ) (hr : 0 < r)
    (inj : ∀ i j, i < r → j < r → (nx s l)^[i] x = (nx s l)^[j] x → i = j) (hact : ∀ i, i + 1 < r → I.Act P l ((nx s l)^[i] x))
    (cl : Prop) (B : Finset G) (v : A) (hv : (nx s l)^[r - 1] x = v)
    (hcl : cl → 2 ≤ r ∧ (I.Frozen P v → x = s v ∧ B = P v) ∧ (I.Free P v → B ⊆ P v ∪ J P) ∧
      (B.card = 3 → ∀ z T, z ≠ v → I.IsEdge z (P z) T → ¬ T ⊂ B) ∧ (I.Main P C v → I.Pair P v → ∃ k ∈ P v, k ∉ B))
    (hop : ¬ cl → I.Free P v ∧ B ⊆ J P ∧ ∀ z T, I.IsEdge z (P z) T → ¬ T ⊂ B)
    (hd : ∀ i, i + 1 < r → Disjoint B (I.gift P l ((nx s l)^[i] x)))
    (hrec : I.IsEdge x (P x) B ∨ (I.Leader P x ∧ (B = {I.b x} ∨ B = I.K x)) ∨
      (cl ∧ I.Main P C x ∧ I.Pair P x ∧ B = {I.tq P x} ∧ I.E P x ⊆ P v ∪ J P))
    (h4 : I.Leader P x → B = {I.b x} → (∀ i, i + 1 < r → ¬ I.K x ⊂ I.gift P l ((nx s l)^[i] x)) ∧
      ∃ k ∈ I.K x, k ∈ J P ∨ ∃ o, k ∈ P o ∧ (P o).card ≤ 2)
    (h4' : ∀ i, i + 1 < r → (nx s l)^[i] x ∈ l.R → I.Leader P (l.ex ((nx s l)^[i] x)) → ¬ I.K (l.ex ((nx s l)^[i] x)) ⊂ B) :
    ∃ P', I.Run P s cl r (fun i => (nx s l)^[i] x) (wH I P s l x B) P' := by
  have hR := hP.toRegular
  have H0 : wH I P s l x B 0 = B := rfl
  have giv : ∀ i j, i < r → Gives cl r i j → (i + 1 < r ∧ j = i + 1) ∨ (cl ∧ (nx s l)^[i] x = v ∧ j = 0) := by
    rintro i j hi (⟨rfl, h⟩ | ⟨h, h1, rfl⟩)
    · exact Or.inl ⟨h, rfl⟩
    · refine Or.inr ⟨h, ?_, rfl⟩
      obtain rfl : i = r - 1 := by omega
      exact hv
  -- a main pair agent keeps a good of its base
  have keep : ∀ j, j < r → I.Main P C ((nx s l)^[j] x) → I.Pair P ((nx s l)^[j] x) →
      ∃ k ∈ P ((nx s l)^[j] x), ∀ i, Gives cl r j i → k ∉ wH I P s l x B i := by
    intro j hj hm hp
    have hc := (hp.facts hR).1
    by_cases h1 : j + 1 < r
    · suffices ∃ k ∈ P ((nx s l)^[j] x), k ∉ I.gift P l ((nx s l)^[j] x) by
        obtain ⟨k, hk, hk'⟩ := this
        refine ⟨k, hk, fun i hg => ?_⟩
        rcases giv j i hj hg with ⟨_, rfl⟩ | ⟨h, _, rfl⟩
        · rw [wH_succ]; exact hk'
        · rcases hg with h | h <;> omega
      have ha := (hact j h1).resolve_right hp.free
      by_contra hcon
      push Not at hcon
      by_cases hr : (nx s l)^[j] x ∈ l.R
      · rw [gift_rel hr] at hcon
        have := card_le_card (show P ((nx s l)^[j] x) ⊆ _ from hcon); rw [hc] at this; simp at this
      · rw [gift_load ha hr] at hcon
        have h2 := L.pair _ ha hm hp hr
        rw [inter_eq_right.2 (show P ((nx s l)^[j] x) ⊆ _ from hcon)] at h2; omega
    · obtain rfl : j = r - 1 := by omega
      by_cases h : cl
      · rw [hv] at hm hp ⊢
        obtain ⟨k, hk, hk'⟩ := (hcl h).2.2.2.2 hm hp
        refine ⟨k, hk, fun i hg => ?_⟩
        rcases giv _ i hj hg with ⟨h', _⟩ | ⟨_, _, rfl⟩
        exacts [absurd h' h1, hk']
      · obtain ⟨k, hk⟩ := card_pos.1 (by omega : 0 < (P ((nx s l)^[r - 1] x)).card)
        refine ⟨k, hk, fun i hg => ?_⟩
        rcases giv _ i hj hg with ⟨h', _⟩ | ⟨h', _⟩
        exacts [absurd h' h1, absurd h' h]
  refine Run.exists I hr (fun h => (hcl h).1) inj (fun h => (hop h).2.1) (fun h => by simp only [hv]; exact (hop h).1)
    (fun i j hi h hf => ?_) (fun i j hi h hf => ?_) (fun i j hi hj hij => ?_) (fun j hj => ?_)
    (fun i j hi h h3 => ?_) (fun h => (hop h).2.2) (fun j hj hl e => ?_)
  · rcases giv i j hi h with ⟨h1, rfl⟩ | ⟨h1, e, rfl⟩
    · rw [wH_succ, L.gift_frozen hf]
      exact ⟨by simp only [Function.iterate_succ_apply']; exact L.nx_frozen hf, rfl⟩
    · simp only [e] at hf ⊢; exact (hcl h1).2.1 hf
  · rcases giv i j hi h with ⟨h1, rfl⟩ | ⟨h1, e, rfl⟩
    · rw [wH_succ]
      exact fun g hg => mem_union.2 ((L.gift_sub _ (hact i h1) g hg).imp id (·.1))
    · simp only [e] at hf ⊢; exact (hcl h1).2.2.1 hf
  · rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · rw [wH_succ]; exact hd j hj
    · rw [wH_succ]; exact (hd i hi).symm
    · rw [wH_succ, wH_succ]
      exact L.gift_disj hR _ _ (hact i hi) (hact j hj) fun e => by have := inj _ _ (by omega) (by omega) e; omega
  · rcases j with _ | j
    · rcases hrec with h | h | ⟨hc, h1, h2, h3, h5⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h2, h3, ⟨r - 1, by omega, Or.inr ⟨hc, by omega, rfl⟩, by simp only [hv]; exact h5⟩, keep 0 hj h1 h2⟩)
    · unfold Recv
      rw [wH_succ]
      have key : ∀ y, I.Act P l y → I.IsEdge (nx s l y) (P (nx s l y)) (I.gift P l y) ∨
          (I.Leader P (nx s l y) ∧ (I.gift P l y = {I.b (nx s l y)} ∨ I.gift P l y = I.K (nx s l y))) ∨
          (I.Main P C (nx s l y) ∧ I.Pair P (nx s l y) ∧ I.gift P l y = {I.tq P (nx s l y)} ∧ I.E P (nx s l y) ⊆ P y ∪ J P) := by
        intro y hy
        rcases hy with hy | hy
        · rw [nx_load hy]
          by_cases hr : y ∈ l.R
          · have h1 := L.rels y hr
            rw [gift_rel hr]
            rcases h1.1 with h2 | h2
            · exact Or.inr (Or.inl ⟨h2, Or.inl (by rw [h2.tm_eq])⟩)
            · refine Or.inr (Or.inr ⟨⟨Or.inr h2.1, h2.2⟩, h2.1, by rw [h2.1.tm_eq], ?_⟩)
              rw [← ((h2.1.facts hR).2.2.1 _).1 (L.edge y hy)]; exact L.sub y hy
          · rw [gift_load hy hr]; exact Or.inl (L.edge y hy)
        · rw [L.nx_frozen hy, L.gift_frozen hy]
          obtain ⟨g, hg, hn⟩ := hy
          rw [hg]; exact Or.inl (hs _ g hg hn).1
      have h := key _ (hact j hj)
      rw [← Function.iterate_succ_apply' (nx s l) j x] at h
      rcases h with h | h | ⟨h1, h2, h3, h5⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h2, h3, ⟨j, by omega, Or.inl ⟨rfl, hj⟩, h5⟩, keep (j + 1) hj h1 h2⟩)
  · rcases giv i j hi h with ⟨h1, rfl⟩ | ⟨h1, e, rfl⟩
    · rw [wH_succ] at h3 ⊢
      rcases hact i h1 with h2 | h2
      · by_cases hr : (nx s l)^[i] x ∈ l.R
        · rw [gift_rel hr] at h3; simp at h3
        · rw [gift_load h2 hr]; exact L.min _ h2
      · rw [L.gift_frozen h2, h2.card] at h3; omega
    · simp only [e]; exact (hcl h1).2.2.2.1 h3
  · rcases j with _ | j
    · obtain ⟨h1, h2⟩ := h4 hl e
      refine ⟨fun i hi hss => ?_, h2⟩
      rcases i with _ | i
      · rw [e] at hss
        have := card_lt_card hss; have := I.K_card x hl.1.1; simp only [Function.iterate_zero, id, card_singleton] at *; omega
      · rw [wH_succ] at hss; exact h1 i hi hss
    · rw [wH_succ] at e
      simp only [Function.iterate_succ_apply'] at hl e ⊢
      have ha := hact j hj
      have hyL : (nx s l)^[j] x ∈ l.L := ha.resolve_right fun hf => by
        obtain ⟨g, hg, hn⟩ := hf
        rw [L.nx_frozen ⟨g, hg, hn⟩] at hl
        exact hl.no_need g (hs _ g hg hn).1
      rw [nx_load hyL] at hl e ⊢
      have hyR : (nx s l)^[j] x ∈ l.R := by
        by_contra hr
        rw [gift_load hyL hr] at e
        exact hl.not_edge _ (Or.inl e) (L.edge _ hyL)
      refine ⟨fun i hi hss => ?_, ?_⟩
      · have hc := card_lt_card hss
        rw [I.K_card _ hl.1.1] at hc
        rcases i with _ | i
        · exact h4' j hj hyR hl hss
        · rw [wH_succ] at hss hc
          rcases hact i hi with h2 | h2
          · by_cases hr : (nx s l)^[i] x ∈ l.R
            · rw [gift_rel hr] at hc; simp at hc
            · rw [gift_load h2 hr] at hss; exact (L.rels _ hyR).2.2 hl _ h2 hr hss
          · rw [L.gift_frozen h2, h2.card] at hc; omega
      · obtain ⟨_, k, hk, hkT⟩ := hl.edge_mem _ (L.edge _ hyL)
        exact ⟨k, hk, (mem_union.1 (L.sub _ hyL hkT)).symm.imp id fun h => ⟨_, h, L.card2 hR _ hyL⟩⟩

/-! ### Runs along walks that stop -/

theorem Load.free_of_stop {v : A} (hv : ¬ I.Act P l v) : I.Free P v := fun h => hv (Or.inr h)

/-- an open run: `x` takes `B` from `J` and the walk from `x` stops at `v` -/
theorem Load.open (L : I.Load P C l) (hP : I.Maximal P) (hs : I.Succ P s) {x v : A} (hr : I.Reach P s l x v) (hv : ¬ I.Act P l v)
    (B : Finset G) (hB : B ⊆ J P) (hno : ∀ z T, I.IsEdge z (P z) T → ¬ T ⊂ B)
    (hd : ∀ z, I.Reach P s l x z → I.Act P l z → Disjoint B (I.gift P l z))
    (hrec : I.IsEdge x (P x) B ∨ (I.Leader P x ∧ (B = {I.b x} ∨ B = I.K x)))
    (h4 : I.Leader P x → B = {I.b x} → (∀ z, I.Reach P s l x z → I.Act P l z → ¬ I.K x ⊂ I.gift P l z) ∧
      ∃ k ∈ I.K x, k ∈ J P ∨ ∃ o, k ∈ P o ∧ (P o).card ≤ 2)
    (h4' : ∀ z ∈ l.R, I.Reach P s l x z → I.Leader P (l.ex z) → ¬ I.K (l.ex z) ⊂ B) :
    ∃ n P', (nx s l)^[n] x = v ∧ (∀ i, i < n → I.Act P l ((nx s l)^[i] x)) ∧
      I.Run P s False (n + 1) (fun i => (nx s l)^[i] x) (wH I P s l x B) P' := by
  obtain ⟨n, h1, rfl⟩ := hr
  have re : ∀ i, i ≤ n → I.Reach P s l x ((nx s l)^[i] x) := fun i hi => ⟨i, fun j hj => h1 j (by omega), rfl⟩
  obtain ⟨P', R⟩ := L.run hP hs x (n + 1) (by omega) (walk_inj _ (I.Act P l) x n h1 hv) (fun i hi => h1 i (by omega)) False B _ rfl
    (fun h => h.elim) (fun _ => ⟨Load.free_of_stop hv, hB, hno⟩) (fun i hi => hd _ (re i (by omega)) (h1 i (by omega)))
    (hrec.imp id Or.inl) (fun hl e => ⟨fun i hi => (h4 hl e).1 _ (re i (by omega)) (h1 i (by omega)), (h4 hl e).2⟩)
    (fun i hi h => h4' _ h (re i (by omega)))
  exact ⟨n, P', rfl, h1, R⟩

/-- a closed run: the walk from `x` stops at `v`, and `v` gives `B` to `x` -/
theorem Load.close (L : I.Load P C l) (hP : I.Maximal P) (hs : I.Succ P s) {x v : A} (hr : I.Reach P s l x v) (hv : ¬ I.Act P l v)
    (hne : x ≠ v) (B : Finset G) (hB : B ⊆ P v ∪ J P) (hno : ∀ z T, z ≠ v → I.IsEdge z (P z) T → ¬ T ⊂ B)
    (hk : I.Main P C v → I.Pair P v → ∃ k ∈ P v, k ∉ B)
    (hd : ∀ z, I.Reach P s l x z → I.Act P l z → Disjoint B (I.gift P l z))
    (hrec : I.IsEdge x (P x) B ∨ (I.Leader P x ∧ (B = {I.b x} ∨ B = I.K x)) ∨
      (I.Main P C x ∧ I.Pair P x ∧ B = {I.tq P x} ∧ I.E P x ⊆ P v ∪ J P))
    (h4 : I.Leader P x → B = {I.b x} → (∀ z, I.Reach P s l x z → I.Act P l z → ¬ I.K x ⊂ I.gift P l z) ∧
      ∃ k ∈ I.K x, k ∈ J P ∨ ∃ o, k ∈ P o ∧ (P o).card ≤ 2)
    (h4' : ∀ z ∈ l.R, I.Reach P s l x z → I.Leader P (l.ex z) → ¬ I.K (l.ex z) ⊂ B) :
    ∃ n P', (nx s l)^[n] x = v ∧ (∀ i, i < n → I.Act P l ((nx s l)^[i] x)) ∧
      I.Run P s True (n + 1) (fun i => (nx s l)^[i] x) (wH I P s l x B) P' := by
  obtain ⟨n, h1, rfl⟩ := hr
  have re : ∀ i, i ≤ n → I.Reach P s l x ((nx s l)^[i] x) := fun i hi => ⟨i, fun j hj => h1 j (by omega), rfl⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => hne (by subst h; rfl)
  obtain ⟨P', R⟩ := L.run hP hs x (n + 1) (by omega) (walk_inj _ (I.Act P l) x n h1 hv) (fun i hi => h1 i (by omega)) True B _ rfl
    (fun _ => ⟨by omega, fun h => absurd h (Load.free_of_stop hv), fun _ => hB, fun _ => hno, hk⟩) (fun h => absurd trivial h)
    (fun i hi => hd _ (re i (by omega)) (h1 i (by omega)))
    (hrec.imp id (Or.imp id fun h => ⟨trivial, h⟩)) (fun hl e => ⟨fun i hi => (h4 hl e).1 _ (re i (by omega)) (h1 i (by omega)), (h4 hl e).2⟩)
    (fun i hi h => h4' _ h (re i (by omega)))
  exact ⟨n, P', rfl, h1, R⟩

/-- where an agent of the walk is in the run -/
theorem run_idx {x z : A} {n : ℕ} (hv : ¬ I.Act P l ((nx s l)^[n] x)) (hz : I.Reach P s l x z) (ha : I.Act P l z) :
    ∃ i, i < n ∧ (nx s l)^[i] x = z := by
  obtain ⟨i, hi, rfl⟩ := WReach.idx n hv hz
  exact ⟨i, lt_of_le_of_ne hi fun h => hv (h ▸ ha), rfl⟩

/-- if a run contains the gift `T_m` of a loaded agent, then the exit is soft -/
theorem Load.gift_run (L : I.Load P C l) (hP : I.Maximal P) (hs : I.Succ P s) {cl : Prop} {x z : A} {n : ℕ} {B : Finset G} {P' : State A G}
    (R : I.Run P s cl (n + 1) (fun i => (nx s l)^[i] x) (wH I P s l x B) P') (hv : ¬ I.Act P l ((nx s l)^[n] x))
    (hz : I.Reach P s l x z) (hL : z ∈ l.L) (hR : z ∉ l.R) : I.Soft P (l.ex z) ∧ l.T z = I.K (l.ex z) := by
  obtain ⟨i, hi, rfl⟩ := run_idx hv hz (Or.inl hL)
  have := R.two_goods hP hs (i + 1) (by omega)
  simp only [wH_succ, gift_load hL hR, Function.iterate_succ_apply', nx_load hL] at this
  exact this (L.edge _ hL) (L.two hP.toRegular _ hL)

end Core
end EFX.K4
