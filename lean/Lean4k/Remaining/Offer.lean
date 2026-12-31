import Lean4k.Remaining.Spare
import Lean4k.Loading.Small
/-! # Section 7: Steps 1 and 2 of Proposition 7.4 -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- Step 1: `v` takes the goods `U` from the pile, and `g` is the last one. `T` is an offer to the blocker `x`. -/
structure Offer (P : State A G) (F : Sys A G) (H : A → Finset G) (v x : A) (U : Finset G) (g : G) (T : Finset G) : Prop where
  pile : U ⊆ pile P H
  last : g ∈ U
  before : I.Clean P v (P v ∪ U.erase g)
  ne : x ≠ v
  claim : I.Claim x (P x) T
  sub : T ⊆ P v ∪ U
  clean : I.Clean P v T
  two : 2 ≤ T.card
  meets : ¬ Disjoint T (P v)
  /-- if `T` covers the pair of `v`, then `x ∈ W` -/
  covers : I.Middle P v → P v ⊆ T → I.InW P F x

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {H : A → Finset G} {X : A → Finset G → Prop}
/-- `v` takes the whole pile -/
def TakesPile (P : State A G) (H : A → Finset G) (v : A) (X : G → A) : Prop := ∀ g, g ∈ P (X g) ∪ H (X g) ∨ (g ∈ pile P H ∧ X g = v)
/-- if `v` can take the whole pile, then the state can finish -/
theorem Loaded.take_pile (h : I.Loaded P F s l H) (hP : I.Valid P) (v : A) (hv : v ∉ l.L) (hc : I.Clean P v (P v ∪ pile P H)) {X : G → A}
    (hX : TakesPile P H v X) : I.IsFinish P X := by
  classical
  refine ⟨fun i g hg => ?_, fun i => ?_⟩
  · rcases hX g with h1 | ⟨h1, -⟩
    · rcases mem_union.1 h1 with h1 | h1
      · exact hP.toIsState.uniq h1 hg
      · exact absurd hg ((mem_J g).1 (h.store.sub _ h1) i)
    · exact absurd hg ((mem_J g).1 ((mem_pile g).1 h1).1 i)
  · by_cases hi : i = v
    · subst hi
      refine hc.mono fun g hg => ?_
      rcases hX g with h1 | ⟨h1, -⟩
      · rw [(mem_filter.1 hg).2, h.store.only i hv, union_empty] at h1; exact mem_union_left _ h1
      · exact mem_union_right _ h1
    · refine (h.store.clean i).mono fun g hg => ?_
      rcases hX g with h1 | ⟨-, h1⟩
      · rwa [(mem_filter.1 hg).2] at h1
      · exact absurd ((mem_filter.1 hg).2.symm.trans h1) hi
open Classical in
theorem takesPile_exists (P : State A G) (H : A → Finset G) (v : A) : ∃ X, TakesPile P H v X := by
  let X : G → A := fun g => if h1 : ∃ i, g ∈ P i ∪ H i then h1.choose else v
  refine ⟨X, fun g => ?_⟩
  by_cases h1 : ∃ i, g ∈ P i ∪ H i
  · left; have : X g = h1.choose := dif_pos h1
    rw [this]; exact h1.choose_spec
  · right; refine ⟨?_, dif_neg h1⟩
    push Not at h1
    exact (mem_pile g).2 ⟨(mem_J g).2 fun i hi => h1 i (mem_union_left _ hi), fun i hi => h1 i (mem_union_right _ hi)⟩
/-- all soft agents are loaded, so the pile contains no claim -/
theorem Ready.no_pile_claim (h : I.Ready P F s l H) (hN : I.NoGain P) (hTr : I.Tried P F s l X) (hs : I.Points P s) (x : A) (T : Finset G) (hT : I.Claim x (P x) T) :
    ¬ T ⊆ pile P H := fun hsub => by
  classical
  obtain ⟨⟨y, T'⟩, h1, h2⟩ := (univ.filter fun p : A × Finset G => I.Claim p.1 (P p.1) p.2 ∧ p.2 ⊆ pile P H).exists_min_image (fun p => p.2.card)
    ⟨(x, T), by simpa using ⟨hT, hsub⟩⟩
  simp only [mem_filter, mem_univ, true_and] at h1 h2
  obtain ⟨h3, h4, -⟩ := h.pile_claim hN hTr hs T' h1.2 (fun z T'' h5 h6 =>
    absurd (h2 (z, T'') ⟨h5, h6.1.trans h1.2⟩) (not_le.2 (card_lt_card h6))) y h1.1
  exact h4 (h.small y h3.1)
/-- Step 1. The goods `U` are a set from the pile that `v` cannot take, but it can take them without `g`. `T` is a smallest claim that
`Y_v ∪ U` strictly contains. -/
theorem Ready.offer (h : I.Ready P F s l H) (hF : I.Calm P F) (hTr : I.Tried P F s l X) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (hk : I.Lazy P v ∨ I.Middle P v) {x : A} {U : Finset G} {g : G} {T : Finset G} (hU1 : U ⊆ pile P H) (hg : g ∈ U)
    (hbef : I.Clean P v (P v ∪ U.erase g)) (hT : x ≠ v ∧ I.Claim x (P x) T ∧ T ⊂ P v ∪ U)
    (hTmin : ∀ p : A × Finset G, p.1 ≠ v ∧ I.Claim p.1 (P p.1) p.2 ∧ p.2 ⊂ P v ∪ U → T.card ≤ p.2.card)
    (hfull : I.Middle P v → F v = none → ¬ I.FullSys P (Function.update F v (some (x, T)))) : I.Offer P F H v x U g T := by
  classical
  have hN := hF.noGain
  have hP := hN.valid
  have hvf := (hP.two_goods v hk).1
  have hJ : pile P H ⊆ J P := fun g hg => ((mem_pile g).1 hg).1
  obtain ⟨h1, h2, h3⟩ := hT
  have hcl : I.Clean P v T := fun j T' hj hT' hlt => absurd (hTmin (j, T') ⟨hj, hT', hlt.trans h3⟩) (not_le.2 (card_lt_card hlt))
  have hsub : T ⊆ P v ∪ pile P H := h3.1.trans (union_subset_union_right hU1)
  have h2T := hP.two v hvf x T h2 (hsub.trans (union_subset_union_right hJ))
  refine ⟨hU1, hg, hbef, h1, h2, h3.1, hcl, h2T, fun hd => ?_, fun hm hPT => ?_⟩
  · exact h.no_pile_claim hN hTr hs x T h2 fun g' hg' => (mem_union.1 (hsub hg')).resolve_left (disjoint_left.1 hd hg')
  · by_contra hW
    have hFv : F v = none := by
      by_contra h'
      obtain ⟨⟨x', T'⟩, h'⟩ := Option.ne_none_iff_exists'.1 h'
      exact hv (h.load.full v x' T' h').1
    refine hfull hm hFv (hF.1.2.add v x T hFv hk h1 h2 ?_ hcl (fun m x' T' hm' => ?_) (fun h' => absurd hm h'.not_middle) fun _ => ?_)
    · by_cases he : T = P v
      · exact .inl he
      · obtain ⟨e, he1, he2⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hPT (Ne.symm he))
        have h4 := (I.claim_hold x _ _ (hP.hold x) h2).2.1
        exact .inr ⟨e, hJ ((mem_union.1 (hsub he1)).resolve_left he2),
          (eq_of_subset_of_card_le (insert_subset he1 hPT) (by rw [card_insert_of_notMem he2, hm.2.1]; omega)).symm⟩
    · obtain ⟨h4, h5, -, h7⟩ := h.load.full m x' T' hm'
      have := h.disj_new hP v hv T hsub m fun e => hv (e ▸ h4)
      rwa [gift_load h4 h5, h7] at this
    · unfold InW at hW
      rw [not_or] at hW
      exact ⟨hW.1, fun h' => Option.isSome_iff_ne_none.2 fun h'' => hW.2 ⟨h', h''⟩⟩
/-- the data of Step 1 exist if `v` cannot take the whole pile -/
theorem offer_data (hP : I.Valid P) (v : A) (hc : ¬ I.Clean P v (P v ∪ pile P H)) :
    ∃ x U g T, U ⊆ pile P H ∧ g ∈ U ∧ I.Clean P v (P v ∪ U.erase g) ∧ (x ≠ v ∧ I.Claim x (P x) T ∧ T ⊂ P v ∪ U) ∧
      ∀ p : A × Finset G, p.1 ≠ v ∧ I.Claim p.1 (P p.1) p.2 ∧ p.2 ⊂ P v ∪ U → T.card ≤ p.2.card := by
  classical
  obtain ⟨U, hU, hmin⟩ := ((pile P H).powerset.filter fun U => ¬ I.Clean P v (P v ∪ U)).exists_min_image card
    ⟨pile P H, mem_filter.2 ⟨mem_powerset_self _, hc⟩⟩
  obtain ⟨hU1, hU2⟩ := mem_filter.1 hU
  have hU1 := mem_powerset.1 hU1
  obtain ⟨g, hg⟩ : U.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.1 hne, union_empty] at hU2
    exact hU2 (hP.v2 v)
  have hbef : I.Clean P v (P v ∪ U.erase g) := by
    by_contra h'
    have := hmin (U.erase g) (mem_filter.2 ⟨mem_powerset.2 ((erase_subset _ _).trans hU1), h'⟩)
    have h1 := card_erase_lt_of_mem hg; omega
  -- the offer
  have hex : ∃ p : A × Finset G, p.1 ≠ v ∧ I.Claim p.1 (P p.1) p.2 ∧ p.2 ⊂ P v ∪ U := by
    unfold Clean at hU2
    push Not at hU2
    obtain ⟨x, T, h1, h2, h3⟩ := hU2
    exact ⟨(x, T), h1, h2, h3⟩
  obtain ⟨⟨x, T⟩, hT, hTmin⟩ := (univ.filter fun p : A × Finset G => p.1 ≠ v ∧ I.Claim p.1 (P p.1) p.2 ∧ p.2 ⊂ P v ∪ U).exists_min_image
    (fun p => p.2.card) ⟨hex.choose, by simpa using hex.choose_spec⟩
  simp only [mem_filter, mem_univ, true_and] at hT hTmin
  exact ⟨x, U, g, T, hU1, hg, hbef, hT, hTmin⟩
/-- Step 2: the blocker does not reach `v` -/
theorem Ready.not_reach (h : I.Ready P F s l H) (hF : I.Calm P F) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (hk : I.Lazy P v ∨ I.Middle P v) (hr : ∀ r ∈ l.R, I.Reach P s l r v) (x : A) (U : Finset G) (g : G) (T : Finset G)
    (ho : I.Offer P F H v x U g T) (hTr : I.Tried P F s l X) (hX : X x T) : ¬ I.Reach P s l x v := fun ⟨n, ha, hz⟩ => by
  classical
  have hN := hF.noGain
  have hP := hN.valid
  have hvf := (hP.two_goods v hk).1
  have hva : ¬ I.Act P l v := fun h' => h'.elim hv hvf
  have hJ : pile P H ⊆ J P := fun g hg => ((mem_pile g).1 hg).1
  have hsub : T ⊆ P v ∪ pile P H := ho.sub.trans (union_subset_union_right ho.pile)
  have hsubJ : T ⊆ P v ∪ J P := hsub.trans (union_subset_union_right hJ)
  have hn : 1 ≤ n := by
    by_contra hn
    obtain rfl : n = 0 := by omega
    exact ho.ne hz
  have hinj := (h.acyc x).inj n ha
  have hne : ∀ i, i < n → (nx s l)^[i] x ≠ v := fun i hi e => hva (e ▸ ha i hi)
  have hd : ∀ i, i < n → Disjoint T (I.gift P l ((nx s l)^[i] x)) := fun i hi => h.disj_new hP v hv T hsub _ (hne i hi)
  by_cases hcov : I.Middle P v ∧ P v ⊆ T
  · have hW := ho.covers hcov.1 hcov.2
    have hkT : I.key P x ∈ T := hP.key_mem x (hW.imp id fun h' => h'.1) T ho.claim
    obtain ⟨σ, P', hA, ht, h1, -⟩ := h.load.walk_trade hP hs x v n hn hz ha hinj hvf {I.key P x}
      (singleton_subset_iff.2 (hsubJ hkT)) (by
        rcases hW with hW | ⟨hW, hFx⟩
        · exact ⟨_, .inr (.inr ⟨hW, .inl (by rw [hW.key]), rfl⟩)⟩
        · obtain ⟨p, hp, hp'⟩ : ∃ p ∈ P x, p ∉ I.gift P l x := by
            by_contra hc
            have h1 := h.load.gift_half hP x (ha 0 (by omega)) hW hFx
            rw [inter_eq_right.2 fun p hp => by by_contra h'; exact hc ⟨p, hp, h'⟩, hW.2.1] at h1; omega
          exact ⟨_, .inr (.inl ⟨hW, rfl, by rw [← (hW.claim _).1 ho.claim]; exact hsubJ, p, hp, hp', rfl⟩)⟩)
      (fun i hi => (hd i hi).mono_left (singleton_subset_iff.2 hkT)) (fun h' => by simp at h')
      (fun _ _ => ⟨v, T, (hP.two_goods v hk).2.le, hsubJ, ho.claim, hd⟩)
      (fun i _ _ _ hK => by have := card_lt_card hK; rw [I.card_K] at this; simp at this)
      (fun _ _ => (card_le_card inter_subset_left).trans (by simp))
    exact ht.not_middle hN (hTr.still hA) v ((h1 v).2 ⟨n, le_rfl, hz.symm⟩) hcov.1
  · have hm : I.Middle P v → ¬ P v ⊆ T := fun h1 h2 => hcov ⟨h1, h2⟩
    have h2T := ho.two
    obtain ⟨σ, P', hA, ht, h1, h2, h3⟩ := h.load.walk_trade hP hs x v n hn hz ha hinj hvf T hsubJ ⟨_, .inl ⟨ho.claim, rfl⟩⟩ hd (fun _ => ho.clean)
      (fun _ e => by rw [e] at h2T; simp at h2T)
      (fun i hi hl hb => by
        rw [Function.iterate_succ_apply'] at hl hb ⊢
        have hr' := h.load.gift_rel_of hP hs _ (ha i hi) hl (.inl hb)
        have e : nx s l ((nx s l)^[i] x) = l.x ((nx s l)^[i] x) := by rw [nx, if_pos (h.load.rel hr')]
        rw [e] at hl ⊢
        exact h.spare hF hs v hv hk hr x T hTr hX ho.ne ho.claim hsub ho.clean hm _ hr' hl)
      (fun hmid _ => by
        by_contra hc
        have h5 := eq_of_subset_of_card_le (inter_subset_right : T ∩ P v ⊆ P v) (by rw [hmid.2.1]; omega)
        exact hm hmid (h5 ▸ inter_subset_left))
    have hz' : ¬ I.Act P l ((nx s l)^[n] x) := by rw [hz]; exact hva
    have hg : I.Follows P l σ (Function.update (I.gift P l) v T) := hz ▸ walk_follows (S₀ := T) hz' h1 h2
    have h4 := ht.full_two hN (hTr.still hA) v ((h1 v).2 ⟨n, le_rfl, hz.symm⟩) (by rw [h3, Function.update_self]; exact ho.claim)
      (by rw [Function.update_self]; exact h2T)
    rw [h3, Function.update_self] at h4
    obtain ⟨hR, h5⟩ := h.load.land_soft hN ht (hTr.still hA) hg x (h.small x h4.1.1) h4.1 ((h1 x).2 ⟨0, by omega, rfl⟩)
    obtain ⟨v₁, hv₁⟩ := h.load.walk hR
    obtain ⟨k, -, -, h6⟩ := h5 v₁ hv₁
    exact h.load.lands_out hP _ x v h6 hv (h4.2 ▸ hsubJ)

end Core
end EFX.K4
