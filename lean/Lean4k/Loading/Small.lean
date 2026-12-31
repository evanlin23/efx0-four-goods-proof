import Lean4k.Loading.Full
import Lean4k.Loading.Pile
/-! # Section 6: Lemma 6.6 (small agents) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {H : A → Finset G} {X : A → Finset G → Prop}
theorem Clean.mono {i : A} {S S' : Finset G} (h : I.Clean P i S') (hS : S ⊆ S') : I.Clean P i S := fun j T hj hT h' => h j T hj hT (h'.trans_subset hS)
/-- the soft agent `j` takes a good from the bundle of `m` -/
def Takes (I : Core A G) (P : State A G) (l : Ld A G) (H : A → Finset G) (m j : A) : Prop :=
  j ≠ m ∧ I.Soft P j ∧ j ∉ l.L ∧ I.K j ⊂ P m ∪ pile P H
theorem takes_good {m j : A} (hm : (P m).card ≤ 1) (hj : I.Takes P l H m j) : ∃ g ∈ I.K j, g ∈ pile P H := by
  by_contra hc
  push Not at hc
  have h1 : I.K j ⊆ P m := fun g hg => (mem_union.1 (hj.2.2.2.1 hg)).resolve_right (hc g hg)
  have := card_le_card h1; rw [I.card_K] at this; omega
/-- the allocation in which `m` takes the pile, and every soft agent `j` whose `K_j` is strictly contained in the bundle of `m` takes the good `q j`
of it if no other one does -/
def Rest (I : Core A G) (P : State A G) (l : Ld A G) (H : A → Finset G) (m : A) (q : A → G) (X : G → A) : Prop :=
  (∀ j, I.Takes P l H m j → q j ∈ I.K j ∧ q j ∈ pile P H) ∧
  ∀ g, g ∈ P (X g) ∪ H (X g) ∨ (g ∈ pile P H ∧ I.Takes P l H m (X g) ∧ q (X g) = g) ∨ (g ∈ pile P H ∧ X g = m ∧ ∀ j, I.Takes P l H m j → q j ≠ g)
open Classical in
theorem rest_exists (P : State A G) (l : Ld A G) (H : A → Finset G) (m : A) (hm : (P m).card ≤ 1) : ∃ q X, I.Rest P l H m q X := by
  have hg : ∀ j, ∃ g, I.Takes P l H m j → g ∈ I.K j ∧ g ∈ pile P H := fun j => by
    by_cases hj : I.Takes P l H m j
    · obtain ⟨g, h⟩ := takes_good hm hj; exact ⟨g, fun _ => h⟩
    · exact ⟨I.a j, fun h' => absurd h' hj⟩
  choose q hq using hg
  refine ⟨q, fun g => if h1 : ∃ i, g ∈ P i ∪ H i then h1.choose else if h2 : ∃ j, I.Takes P l H m j ∧ q j = g then h2.choose else m, hq, fun g => ?_⟩
  beta_reduce
  by_cases h1 : ∃ i, g ∈ P i ∪ H i
  · left; rw [dif_pos h1]; exact h1.choose_spec
  · have hp : g ∈ pile P H := by
      push Not at h1
      exact (mem_pile g).2 ⟨(mem_J g).2 fun i hi => h1 i (mem_union_left _ hi), fun i hi => h1 i (mem_union_right _ hi)⟩
    right
    rw [dif_neg h1]
    by_cases h2 : ∃ j, I.Takes P l H m j ∧ q j = g
    · left; rw [dif_pos h2]; exact ⟨hp, h2.choose_spec⟩
    · right; rw [dif_neg h2]; exact ⟨hp, rfl, fun j hj e => h2 ⟨j, hj, e⟩⟩
/-- the rest of the bundle of `m` strictly contains a claim, unless this allocation finishes the state -/
theorem Loaded.small_rest (h : I.Loaded P F s l H) (hP : I.Valid P) (m : A) (hm : I.Small P m) (hl : m ∉ l.L) {q : A → G} {X : G → A}
    (hr : I.Rest P l H m q X) (hc : ¬ I.IsFinish P X) :
    P m ⊆ (univ.filter fun g => X g = m) ∧ (univ.filter fun g => X g = m) ⊆ P m ∪ pile P H ∧
      (∀ j, j ≠ m → I.Soft P j → j ∉ l.L → ¬ I.K j ⊂ (univ.filter fun g => X g = m)) ∧
      ∃ x T, x ≠ m ∧ I.Claim x (P x) T ∧ T ⊂ (univ.filter fun g => X g = m) := by
  obtain ⟨hq, hX⟩ := hr
  set S : A → Prop := I.Takes P l H m
  have hHm : H m = ∅ := h.store.only m hl
  have hP1 : ∀ i, ∀ g ∈ P i, X g = i := fun i g hg => by
    rcases hX g with h1 | ⟨h1, -⟩ | ⟨h1, -⟩
    · rcases mem_union.1 h1 with h1 | h1
      · exact hP.toIsState.uniq h1 hg
      · exact absurd hg ((mem_J g).1 (h.store.sub _ h1) i)
    · exact absurd hg ((mem_J g).1 ((mem_pile g).1 h1).1 i)
    · exact absurd hg ((mem_J g).1 ((mem_pile g).1 h1).1 i)
  have hbm : ∀ g, X g = m → g ∈ P m ∪ pile P H ∧ ∀ j, S j → q j ≠ g := fun g e => by
    rcases hX g with h1 | ⟨h1, h2, -⟩ | ⟨h1, -, h2⟩
    · rw [e, hHm, union_empty] at h1
      exact ⟨mem_union_left _ h1, fun j hj e' => (mem_J g).1 ((mem_pile g).1 (e' ▸ (hq j hj).2)).1 m h1⟩
    · exact absurd e h2.1
    · exact ⟨mem_union_right _ h1, h2⟩
  refine ⟨fun g hg => mem_filter.2 ⟨mem_univ g, hP1 m g hg⟩, fun g hg => (hbm g (mem_filter.1 hg).2).1, fun j hj hs hjl hK => ?_, ?_⟩
  · have hS : S j := ⟨hj, hs, hjl, hK.trans_subset fun g hg => (hbm g (mem_filter.1 hg).2).1⟩
    exact (hbm (q j) (mem_filter.1 (hK.1 (hq j hS).1)).2).2 j hS rfl
  · by_contra hno
    refine hc ⟨hP1, fun i => ?_⟩
    by_cases hi : i = m
    · subst hi; exact fun x T h1 h2 h3 => hno ⟨x, T, h1, h2, h3⟩
    by_cases hS : S i
    · have hHi : H i = ∅ := h.store.only i hS.2.2.1
      have hsub : (univ.filter fun g => X g = i) ⊆ insert (q i) (P i) := fun g hg => by
        have e := (mem_filter.1 hg).2
        rcases hX g with h1 | ⟨-, -, h1⟩ | ⟨-, h1, -⟩
        · rw [e, hHi, union_empty] at h1; exact mem_insert_of_mem h1
        · rw [e] at h1; rw [← h1]; exact mem_insert_self _ _
        · exact absurd (e.symm.trans h1) hi
      refine fun j T _ hT => hP.pair_clean i hS.2.1.1.1 _ (hsub.trans (insert_subset (mem_union_right _ ((mem_pile _).1 (hq i hS).2).1) subset_union_left))
        ((card_le_card hsub).trans ((card_insert_le _ _).trans (by have := hS.2.1.1.2.2; omega))) j T hT
    · refine (h.store.clean i).mono fun g hg => ?_
      have e := (mem_filter.1 hg).2
      rcases hX g with h1 | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
      · rwa [e] at h1
      · exact absurd (e ▸ h1) hS
      · exact absurd (e.symm.trans h1) hi
/-- the candidates for the offer of `m` if its bundle is `B` -/
def SmallCand (I : Core A G) (P : State A G) (m : A) (B : Finset G) (p : A × Finset G) : Prop :=
  p.1 ≠ m ∧ I.Claim p.1 (P p.1) p.2 ∧ p.2 ⊂ B ∧ (I.Soft P m → I.K m ⊆ B → p.2 ⊂ I.T3 m)
theorem small_cand (hN : I.NoGain P) (m : A) (hm : I.Small P m) {B : Finset G} (hb : P m ⊆ B) (hXJ : B ⊆ P m ∪ J P)
    (hex : ∃ x T, x ≠ m ∧ I.Claim x (P x) T ∧ T ⊂ B) : ∃ p, I.SmallCand P m B p := by
  by_cases h' : I.Soft P m ∧ I.K m ⊆ B
  · have T := I.T3_facts m
    have hT3 : I.T3 m ⊆ B := fun g hg => by
      simp only [T3, mem_insert, mem_singleton] at hg
      rcases hg with rfl | hg
      · exact hb (by rw [h'.1.2.2]; simp)
      · exact h'.2 (by simpa [Core.K] using hg)
    have h3 := hN.own m (I.T3 m) hm.1 (hT3.trans hXJ) (.inr (.inr (.inr (.inr ⟨T.2.2.1, T.2.1⟩))))
      (by rw [h'.1.2.2, I.score_b, I.score_safe m _ T.2.2.1 T.2.1]; omega)
    unfold Clean at h3
    push Not at h3
    obtain ⟨j, T', h4, h5, h6⟩ := h3
    exact ⟨(j, T'), h4, h5, h6.trans_subset hT3, fun _ _ => h6⟩
  · obtain ⟨x, T, h1, h2, h3⟩ := hex
    exact ⟨(x, T), h1, h2, h3, fun h4 h5 => absurd ⟨h4, h5⟩ h'⟩
/-- the offer of a small agent `m` that is not loaded -/
theorem Loaded.small_offer (h : I.Loaded P F s l H) (hN : I.NoGain P) (hTr : I.Tried P F s l X) (hs : I.Points P s) (m : A)
    (hm : I.Small P m) (hl : m ∉ l.L) {B : Finset G} (hX : B ⊆ P m ∪ pile P H) (hK : ∀ j, j ≠ m → I.Soft P j → j ∉ l.L → ¬ I.K j ⊂ B)
    {x : A} {T : Finset G} (hT : I.SmallCand P m B (x, T)) (hmin : ∀ p, I.SmallCand P m B p → T.card ≤ p.2.card) :
    x ≠ m ∧ I.Claim x (P x) T ∧ T ⊆ P m ∪ pile P H ∧ I.Clean P m T ∧ ¬ Disjoint T (P m) ∧ (I.Soft P x → x ∈ l.L) := by
  classical
  have hP := hN.valid
  have hJ : pile P H ⊆ J P := fun g hg => ((mem_pile g).1 hg).1
  have hXJ : B ⊆ P m ∪ J P := hX.trans (union_subset_union_right hJ)
  obtain ⟨h1, h2, h3, h4⟩ := hT
  simp only at h1 h2 h3 h4
  have hTJ : T ⊆ P m ∪ J P := h3.1.trans hXJ
  have hcl : I.Clean P m T := fun j T' hj hT' hlt =>
    absurd (hmin (j, T') ⟨hj, hT', hlt.trans h3, fun h5 h6 => hlt.trans (h4 h5 h6)⟩) (not_le.2 (card_lt_card hlt))
  have hsoft : I.Soft P x → x ∈ l.L := fun hs' => by
    by_contra hx
    have h5 := hP.two m hm.1 x T h2 hTJ
    rcases (hs'.claim T).1 h2 with rfl | rfl
    · simp at h5
    · exact hK x h1 hs' hx h3
  refine ⟨h1, h2, h3.1.trans hX, hcl, fun hd => ?_, hsoft⟩
  have hTp : T ⊆ pile P H := fun g hg => (mem_union.1 (hX (h3.1 hg))).resolve_left (disjoint_left.1 hd hg)
  have hTc := (I.claim_hold x _ _ (hP.hold x) h2).2.1
  -- `T` strictly contains no claim of `m`
  have hno : ∀ T', I.Claim m (P m) T' → ¬ T' ⊂ T := fun T' hT' hlt => by
    have h5 := card_lt_card hlt
    have h6 : ∀ y T'', I.Claim y (P y) T'' → ¬ T'' ⊂ T' := fun y T'' h' =>
      hP.pair_clean m hm.1 T' (hlt.1.trans hTJ) (by omega) y T'' h'
    obtain ⟨h7, -, h8⟩ := h.pile_claim hN hTr hs T' (hlt.1.trans hTp) h6 m hT'
    have h9 := card_lt_card (h4 h7 (h8 ▸ hlt.1.trans h3.1))
    rw [(I.T3_facts m).1] at h9
    rw [h8, I.card_K] at h5; omega
  obtain ⟨h5, h6, -⟩ := h.pile_claim hN hTr hs T hTp (fun y T' h' => by
    by_cases hy : y = m
    · subst hy; exact hno T' h'
    · exact hcl y T' hy h') x h2
  exact h6 (hsoft h5)
/-- `m` is loaded with the blocker `x` and the offer `T` -/
def Ld.small (l : Ld A G) (m x : A) (T : Finset G) : Ld A G :=
  ⟨insert m l.L, ∅, Function.update l.x m x, Function.update l.T m T, Function.update l.rk m (l.L.sup l.rk + 1)⟩
/-- one more small agent is loaded -/
theorem Loaded.small_add (h : I.Loaded P F s l H) (hN : I.NoGain P) (hS : I.FullSys P F) (hs : I.Points P s) (hR : l.R = ∅)
    (hk : ∀ m ∈ l.L, (F m).isSome ∨ I.Small P m) (m : A) (hm : I.Small P m) (hl : m ∉ l.L) (x : A) (T : Finset G)
    (ho : x ≠ m ∧ I.Claim x (P x) T ∧ T ⊆ P m ∪ pile P H ∧ I.Clean P m T ∧ ¬ Disjoint T (P m) ∧ (I.Soft P x → x ∈ l.L))
    (hTr : I.Tried P F s (l.small m x T) X) : I.Loaded P F s (l.small m x T) (Function.update H m (T ∩ J P)) := by
  classical
  have hP := hN.valid
  obtain ⟨hx, hT, hTs, hcl, hmeet, hsoft⟩ := ho
  have hJ : pile P H ⊆ J P := fun g hg => ((mem_pile g).1 hg).1
  have hTJ : T ∩ J P ⊆ pile P H := fun g hg => by
    rcases mem_union.1 (hTs (mem_inter.1 hg).1) with h' | h'
    · exact absurd h' ((mem_J g).1 (mem_inter.1 hg).2 m)
    · exact h'
  have hPT : P m ⊆ T := fun g hg => by
    obtain ⟨g', h1, h2⟩ := not_disjoint_iff.1 hmeet
    rwa [card_le_one.1 hm.2.2 g hg g' h2]
  have hR' : ∀ y, y ∉ l.R := fun y => by rw [hR]; simp
  have hne : ∀ y ∈ l.L, y ≠ m := fun y hy e => hl (e ▸ hy)
  let l' : Ld A G := l.small m x T
  have ex : ∀ y ∈ l.L, l'.x y = l.x y := fun y hy => Function.update_of_ne (hne y hy) _ _
  have eT : ∀ y ∈ l.L, l'.T y = l.T y := fun y hy => Function.update_of_ne (hne y hy) _ _
  have er : ∀ y ∈ l.L, l'.rk y = l.rk y := fun y hy => Function.update_of_ne (hne y hy) _ _
  have mx : l'.x m = x := Function.update_self _ _ _
  have mT : l'.T m = T := Function.update_self _ _ _
  have mr : l'.rk m = l.L.sup l.rk + 1 := Function.update_self _ _ _
  have hnm : ¬ I.Middle P m := fun h' => by have := h'.2.1; have := hm.2.2; omega
  have hcost : ∀ y ∈ l.L, Disjoint (T ∩ J P) (l.T y) := fun y hy => (h.store.cost y hy (hR' y)).symm.mono_left hTJ
  have hload : I.Load P F s l' := by
    constructor
    · intro y hy; rcases mem_insert.1 hy with rfl | hy
      exacts [.inl hm, h.load.kind y hy]
    · exact empty_subset _
    · intro y hy; rcases mem_insert.1 hy with rfl | hy
      · rw [mx]; exact hx
      · rw [ex y hy]; exact h.load.ne y hy
    · intro y hy; rcases mem_insert.1 hy with rfl | hy
      · rw [mx, mT]; exact hT
      · rw [ex y hy, eT y hy]; exact h.load.claim y hy
    · intro y hy; rcases mem_insert.1 hy with rfl | hy
      · rw [mT]; exact hTs.trans (union_subset_union_right hJ)
      · rw [eT y hy]; exact h.load.sub y hy
    · intro y hy; rcases mem_insert.1 hy with rfl | hy
      · rw [mT]; exact hmeet
      · rw [eT y hy]; exact h.load.meets y hy
    · intro y hy; rcases mem_insert.1 hy with rfl | hy
      · rw [mT]; exact hcl
      · rw [eT y hy]; exact h.load.clean y hy
    · intro y hy z hz _ _ hyz
      rcases mem_insert.1 hy with rfl | hy' <;> rcases mem_insert.1 hz with rfl | hz'
      · exact absurd rfl hyz
      · rw [mT, eT z hz']; exact (hcost z hz').mono_right inter_subset_left
      · rw [mT, eT y hy']; exact ((hcost y hy').mono_right inter_subset_left).symm
      · rw [eT y hy', eT z hz']; exact h.load.cost y hy' z hz' (hR' y) (hR' z) hyz
    · intro y x' T' hF
      obtain ⟨h1, -, h2, h3⟩ := h.load.full y x' T' hF
      exact ⟨mem_insert_of_mem h1, notMem_empty _, (ex y h1).trans h2, (eT y h1).trans h3⟩
    · intro y hy _ hmid hF; rcases mem_insert.1 hy with rfl | hy
      · exact absurd hmid hnm
      · rw [eT y hy]; exact h.load.half y hy (hR' y) hmid hF
    · intro y hy hsm hso; rcases mem_insert.1 hy with rfl | hy
      · rw [mx] at hso ⊢
        have h1 := hsoft hso
        refine ⟨mem_insert_of_mem h1, ?_⟩
        rw [mr, er x h1]; exact Nat.lt_succ_of_le (le_sup (f := l.rk) h1)
      · rw [ex y hy] at hso ⊢
        obtain ⟨h1, h2⟩ := h.load.order y hy hsm hso
        exact ⟨mem_insert_of_mem h1, by rw [er _ h1, er y hy]; exact h2⟩
    · intro r hr; exact absurd hr (notMem_empty _)
    · intro r hr; exact absurd hr (notMem_empty _)
    · intro h'; exact absurd h' not_nonempty_empty
  have hpile : ∀ g, g ∈ pile P (Function.update H m (T ∩ J P)) → g ∈ pile P H ∧ g ∉ T := fun g hg => by
    rw [mem_pile] at hg
    have h1 := hg.2 m
    rw [Function.update_self] at h1
    refine ⟨(mem_pile g).2 ⟨hg.1, fun i hi => ?_⟩, fun h' => h1 (mem_inter.2 ⟨h', hg.1⟩)⟩
    by_cases him : i = m
    · rw [him, h.store.only m hl] at hi; simp at hi
    · have := hg.2 i; rw [Function.update_of_ne him] at this; exact this hi
  have hdis : ∀ i, Disjoint (T ∩ J P) (H i) := fun i => disjoint_left.2 fun g h1 h2 => ((mem_pile g).1 (hTJ h1)).2 i h2
  refine ⟨hload, ⟨fun i => ?_, fun i j hij => ?_, fun i hi => ?_, fun i => ?_, fun y hy _ => ?_, fun y hy _ hsm => ?_⟩,
    hload.acyc_of_no_release hN hTr hS hs rfl fun y hy => (mem_insert.1 hy).elim (fun e => .inr (e ▸ hm)) (hk y)⟩
  · by_cases him : i = m
    · rw [him, Function.update_self]; exact inter_subset_right
    · rw [Function.update_of_ne him]; exact h.store.sub i
  · by_cases him : i = m
    · rw [him, Function.update_self, Function.update_of_ne (fun e => hij (him.trans e.symm))]; exact hdis j
    · rw [Function.update_of_ne him]
      by_cases hjm : j = m
      · rw [hjm, Function.update_self]; exact (hdis i).symm
      · rw [Function.update_of_ne hjm]; exact h.store.disj i j hij
  · rw [Function.update_of_ne fun e : i = m => hi (e ▸ mem_insert_self _ _)]; exact h.store.only i fun h' => hi (mem_insert_of_mem h')
  · by_cases him : i = m
    · rw [him, Function.update_self]; exact hcl.mono (union_subset hPT inter_subset_left)
    · rw [Function.update_of_ne him]; exact h.store.clean i
  · refine disjoint_left.2 fun g h1 h2 => ?_
    rcases mem_insert.1 hy with rfl | hy
    · rw [mT] at h1; exact (hpile g h2).2 h1
    · rw [eT y hy] at h1; exact disjoint_left.1 (h.store.cost y hy (hR' y)) h1 (hpile g h2).1
  · rcases mem_insert.1 hy with rfl | hy
    · rw [mT, Function.update_self]
    · rw [eT y hy, Function.update_of_ne (hne y hy)]; exact h.store.small y hy (hR' y) hsm
/-- Lemma 6.6 -/
theorem small_load (hF : I.Calm P F) (hTr : ∀ l, I.Tried P F s l X) (hs : I.Points P s) (hc : ¬ I.CanFinish P) :
    ∃ l H, I.Ready P F s l H ∧ l.R = ∅ ∧ ∀ m, m ∈ l.L ↔ (F m).isSome ∨ I.Small P m := by
  classical
  have key : ∀ n l H, I.Loaded P F s l H → l.R = ∅ → (∀ m, (F m).isSome → m ∈ l.L) → (∀ m ∈ l.L, (F m).isSome ∨ I.Small P m) →
      (univ.filter fun m => I.Small P m ∧ m ∉ l.L).card = n → ∃ l H, I.Ready P F s l H ∧ l.R = ∅ ∧ ∀ m, m ∈ l.L ↔ (F m).isSome ∨ I.Small P m := by
    intro n
    induction n with
    | zero =>
      intro l H h hR h1 h2 h3
      have h4 : ∀ m, I.Small P m → m ∈ l.L := fun m hm => by
        by_contra hl
        have : m ∈ (univ.filter fun m => I.Small P m ∧ m ∉ l.L) := by simp [hm, hl]
        rw [card_eq_zero.1 h3] at this; simp at this
      exact ⟨l, H, ⟨h, h4⟩, hR, fun m => ⟨h2 m, fun h' => h'.elim (h1 m) (h4 m)⟩⟩
    | succ n ih =>
      intro l H h hR h1 h2 h3
      obtain ⟨m, hm⟩ := card_pos.1 (by omega : 0 < (univ.filter fun m => I.Small P m ∧ m ∉ l.L).card)
      have hm' := (mem_filter.1 hm).2
      have hN := hF.noGain
      obtain ⟨q, X', hr⟩ := I.rest_exists P l H m hm'.1.2.2
      obtain ⟨k1, k2, k3, k4⟩ := h.small_rest hN.valid m hm'.1 hm'.2 hr fun h' => hc ⟨_, h'⟩
      obtain ⟨⟨x, T⟩, hT, hmin⟩ := (univ.filter fun p => I.SmallCand P m (univ.filter fun g => X' g = m) p).exists_min_image (fun p => p.2.card)
        (by
          obtain ⟨p, hp⟩ := small_cand hN m hm'.1 k1 (k2.trans (union_subset_union_right fun g hg => ((mem_pile g).1 hg).1)) k4
          exact ⟨p, by simpa using hp⟩)
      simp only [mem_filter, mem_univ, true_and] at hT hmin
      have h4 := h.small_add hN hF.1.2 hs hR h2 m hm'.1 hm'.2 x T (h.small_offer hN (hTr l) hs m hm'.1 hm'.2 k2 k3 hT hmin) (hTr _)
      obtain ⟨l', H', h4, h5, h6⟩ : ∃ l' H', I.Loaded P F s l' H' ∧ l'.R = ∅ ∧ l'.L = insert m l.L := ⟨_, _, h4, rfl, rfl⟩
      refine ih l' H' h4 h5 (fun y hy => by rw [h6]; exact mem_insert_of_mem (h1 y hy)) (fun y hy => ?_) ?_
      · rw [h6] at hy
        rcases mem_insert.1 hy with rfl | hy
        exacts [.inr hm'.1, h2 y hy]
      · have : (univ.filter fun y => I.Small P y ∧ y ∉ l'.L) = (univ.filter fun y => I.Small P y ∧ y ∉ l.L).erase m := by
          ext y; simp only [mem_filter, mem_univ, true_and, mem_erase, h6, mem_insert]; tauto
        rw [this, card_erase_of_mem hm, h3]; rfl
  obtain ⟨h1, h2, h3⟩ := full_load hF (hTr _) hs
  exact key _ _ _ h1 h2 (fun m => (h3 m).2) (fun m hm => .inl ((h3 m).1 hm)) rfl

end Core
end EFX.K4
