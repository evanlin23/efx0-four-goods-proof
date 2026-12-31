import Lean4k.Loading.Landing
/-! # Section 6: the first part of Lemma 6.6: the full agents are loaded -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {X : A → Finset G → Prop}
/-- if nobody is released, then a ring of the pointers has no loaded small agent and no full agent in it, so no walk returns -/
theorem Load.acyc_of_no_release (h : I.Load P F s l) (hN : I.NoGain P) (hT : I.Tried P F s l X) (hF : I.FullSys P F) (hs : I.Points P s) (hR : l.R = ∅)
    (hk : ∀ m ∈ l.L, (F m).isSome ∨ I.Small P m) : I.Acyc P s l := fun x => by
  by_contra hns
  have hP := hN.valid
  obtain ⟨y, n, -, ha, hc, hi⟩ := ring_of_not_stops hns
  obtain ⟨σ, P', hA, ht, h1, h2⟩ := h.ring_trade hP hs y n ha hc hi
  have hact : ∀ z, σ z ≠ z → I.Act P l z := fun z hz => by obtain ⟨i, _, rfl⟩ := (h1 z).1 hz; exact ha i
  have hg : I.Follows P l σ (I.gift P l) := fun m hm hσ => ⟨by rw [h2 m hσ, nx, if_pos hm], rfl⟩
  -- no agent of the ring is loaded
  have hf : ∀ z, σ z ≠ z → I.Frozen P z := fun z hz => (hact z hz).resolve_left fun hl => by
    have hr : z ∉ l.R := by rw [hR]; simp
    by_cases hsm : I.Small P z
    · obtain ⟨r, hr, -⟩ := h.land_chain hN ht (hT.still hA) hg z hl hr hz (.inl hsm)
      rw [hR] at hr; simp at hr
    · obtain ⟨⟨x, T⟩, hF'⟩ := Option.isSome_iff_exists.1 ((hk z hl).resolve_right hsm)
      rcases h.kind z hl with h' | h' | h'
      · exact hsm h'
      · have h3 := h.claim z hl
        have e1 := (hg z hl hz).1
        have e2 : I.gift P l z = l.T z := gift_load hl hr
        have hc : (l.T z).card = 3 := by rw [(h.full z x T hF').2.2.2]; exact hF.lazy z x T hF' h'
        have := ht.full_two hN (hT.still hA) z hz (by rw [e1, e2]; exact h3) (by rw [e2]; omega)
        rw [e2] at this
        have h4 := I.card_K (σ z)
        rw [← this.2] at h4; omega
      · exact ht.not_middle hN (hT.still hA) z hz h'
  have hy : σ y ≠ y := (h1 y).2 ⟨0, by omega, rfl⟩
  have hno : ∀ z, σ z ≠ z → ¬ I.Falls P P' (σ z) := fun z hz h' => by
    obtain ⟨h3, h4, -⟩ := h.gift_T1 hP hs z (hf z hz)
    obtain ⟨g, hg, -⟩ := hf z hz
    rw [hg, ← h2 z hz] at h4
    exact hP.no_want _ (.inl h'.1) g h4
  have hy' : σ (σ y) ≠ σ y := fun e => hy (σ.injective e)
  have hz' : σ (σ (σ y)) ≠ σ (σ y) := fun e => hy' (σ.injective e)
  rcases ht.kinds hN (hT.still hA) _ hz' with h' | h' | h'
  · exact hno _ hy' h'
  · have := h'.2.2.2; rw [Equiv.symm_apply_apply] at this; exact hno _ hy this
  · have h3 := h'.2.1
    rw [Equiv.symm_apply_apply] at h3
    obtain ⟨h4, -⟩ := h.gift_T1 hP hs _ (hf _ hy')
    obtain ⟨g, hg, -⟩ := hf _ hy'
    have := I.card_K (σ (σ y))
    rw [← h3, h4, hg] at this; simp at this
/-- the loading of the full agents -/
def fullLd (F : Sys A G) : Ld A G :=
  ⟨univ.filter fun m => (F m).isSome, ∅, fun m => ((F m).map Prod.fst).getD m, fun m => ((F m).map Prod.snd).getD ∅, fun _ => 0⟩
/-- each full agent stores its cost -/
noncomputable def fullSt (P : State A G) (F : Sys A G) : A → Finset G := fun i => if i ∈ (fullLd F).L then (fullLd F).T i ∩ J P else ∅
theorem full_load (hF : I.Calm P F) (hT : I.Tried P F s (fullLd F) X) (hs : I.Points P s) :
    I.Loaded P F s (fullLd F) (fullSt P F) ∧ (fullLd F).R = ∅ ∧ ∀ m, m ∈ (fullLd F).L ↔ (F m).isSome := by
  classical
  have hP := hF.1.1
  have hS := hF.1.2
  have hN := hF.noGain
  have two : ∀ m x T, F m = some (x, T) → ¬ I.Frozen P m ∧ (P m).card = 2 := fun m x T h => hP.two_goods m (hS.kind m x T h)
  generalize hl0 : fullLd F = l at *
  have hl : ∀ m, m ∈ l.L ↔ (F m).isSome := fun m => by simp [← hl0, fullLd]
  have hv : ∀ m x T, F m = some (x, T) → l.x m = x ∧ l.T m = T := fun m x T h => by simp [← hl0, fullLd, h]
  have hex : ∀ m ∈ l.L, F m = some (l.x m, l.T m) := fun m hm => by
    obtain ⟨⟨x, T⟩, h⟩ := Option.isSome_iff_exists.1 ((hl m).1 hm)
    rw [(hv m x T h).1, (hv m x T h).2, h]
  have hoff : ∀ m ∈ l.L, P m ⊆ l.T m ∧ l.T m ⊆ P m ∪ J P := fun m hm => by
    rcases hS.offer m _ _ (hex m hm) with h | ⟨e, he, h⟩ <;> rw [h]
    · exact ⟨subset_rfl, subset_union_left⟩
    · exact ⟨subset_insert _ _, insert_subset (mem_union_right _ he) subset_union_left⟩
  have hR : l.R = ∅ := by rw [← hl0]; rfl
  have hr0 : ∀ r, r ∉ l.R := fun r => by rw [hR]; simp
  have hload : I.Load P F s l := by
    refine ⟨fun m hm => .inr (hS.kind m _ _ (hex m hm)), by rw [hR]; exact empty_subset _, fun m hm => hS.ne m _ _ (hex m hm), fun m hm => hS.claim m _ _ (hex m hm),
      fun m hm => (hoff m hm).2, fun m hm hd => ?_, fun m hm => hS.clean m _ _ (hex m hm), fun m hm m' hm' _ _ hne => ?_, fun m x T h => ?_,
      fun m hm _ _ h => ?_, fun m hm hs => ?_, fun r hr => ?_, fun r hr => ?_, fun h => ?_⟩
    · have h1 := (two m _ _ (hex m hm)).2
      obtain ⟨g, hg⟩ := card_pos.1 (by omega : 0 < (P m).card)
      exact disjoint_left.1 hd ((hoff m hm).1 hg) hg
    · exact (hS.disj m m' _ _ _ _ hne (hex m hm) (hex m' hm')).mono inter_subset_left inter_subset_left
    · exact ⟨(hl m).2 (by rw [h]; rfl), hr0 m, hv m x T h⟩
    · rw [hex m hm] at h; simp at h
    · have := (two m _ _ (hex m hm)).2; have := hs.2.2; omega
    · exact absurd hr (hr0 r)
    · exact absurd hr (hr0 r)
    · rw [hR] at h; exact absurd h not_nonempty_empty
  have hH : ∀ i, (if i ∈ l.L then l.T i ∩ J P else ∅) ⊆ J P := fun i => by
    split_ifs
    exacts [inter_subset_right, empty_subset _]
  have hH0 : fullSt P F = fun i => if i ∈ l.L then l.T i ∩ J P else ∅ := by unfold fullSt; rw [hl0]
  rw [hH0]
  refine ⟨⟨hload, ⟨hH, fun i j hij => ?_, fun i hi => if_neg hi, fun i => ?_, fun m hm _ => ?_,
    fun m hm _ _ => if_pos hm⟩, hload.acyc_of_no_release hN hT hS hs hR fun m hm => .inl ((hl m).1 hm)⟩, hR, hl⟩
  · split_ifs with h1 h2
    exacts [hload.cost i h1 j h2 (hr0 _) (hr0 _) hij, disjoint_empty_right _, disjoint_empty_left _, disjoint_empty_left _]
  · split_ifs with h1
    · have : P i ∪ l.T i ∩ J P = l.T i := by
        ext g
        have h2 := @(hoff i h1).1 g
        have h3 := @(hoff i h1).2 g
        simp only [mem_union, mem_inter] at h3 ⊢; tauto
      rw [this]; exact hload.clean i h1
    · rw [union_empty]; exact hP.v2 i
  · refine disjoint_left.2 fun g h1 h2 => ?_
    rw [mem_pile] at h2
    refine h2.2 m ?_
    rw [if_pos hm]; exact mem_inter.2 ⟨h1, h2.1⟩

end Core
end EFX.K4
