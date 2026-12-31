import Lean4k.Loading.Defs
/-! # Section 7: Lemma 7.1 (full agents stay full) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P P' : State A G} {F : Sys A G} {σ : Equiv.Perm A} {S : A → Finset G}
/-- the leftover goods after a trade -/
theorem Trade.J_iff (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.Still P P' σ) (g : G) :
    g ∈ J P' ↔ (∀ x, σ x = x → g ∉ P x) ∧ ∀ y, σ y ≠ y → g ∉ S y := by
  rw [mem_J]
  constructor
  · intro h'
    refine ⟨fun x hx hg => h' x (by rw [h.rest x hx]; exact hg), fun y hy hg => h' (σ y) ?_⟩
    rw [h.holding hN hq _ fun e => hy (σ.injective e), Equiv.symm_apply_apply]; exact hg
  · rintro ⟨h1, h2⟩ x hg
    by_cases hx : σ x = x
    · rw [h.rest x hx] at hg; exact h1 x hx hg
    · rw [h.holding hN hq x hx] at hg; exact h2 _ (h.symm_ne x hx) hg
theorem FullSys.offer_sub (h : I.FullSys P F) {m x : A} {T : Finset G} (hF : F m = some (x, T)) : P m ⊆ T ∧ T ⊆ P m ∪ J P := by
  rcases h.offer m x T hF with rfl | ⟨e, he, rfl⟩
  · exact ⟨subset_rfl, subset_union_left⟩
  · exact ⟨subset_insert _ _, insert_subset (mem_union_right _ he) subset_union_left⟩
/-- one more agent is full -/
theorem FullSys.add (h : I.FullSys P F) (v x : A) (T : Finset G) (hF : F v = none) (h1 : I.Lazy P v ∨ I.Middle P v) (h2 : x ≠ v)
    (h3 : I.Claim x (P x) T) (h4 : T = P v ∨ ∃ e ∈ J P, T = insert e (P v)) (h5 : I.Clean P v T)
    (h6 : ∀ m x' T', F m = some (x', T') → Disjoint T T') (h7 : I.Lazy P v → T.card = 3)
    (h8 : I.Middle P v → ¬ I.Leader P x ∧ (I.Middle P x → (F x).isSome)) : I.FullSys P (Function.update F v (some (x, T))) := by
  have key : ∀ m y T', Function.update F v (some (x, T)) m = some (y, T') → (m = v ∧ y = x ∧ T' = T) ∨ (m ≠ v ∧ F m = some (y, T')) := by
    intro m y T' h
    by_cases hm : m = v
    · subst hm
      rw [Function.update_self, Option.some.injEq, Prod.mk.injEq] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
    · rw [Function.update_of_ne hm] at h; exact .inr ⟨hm, h⟩
  have some' : ∀ y, (F y).isSome → (Function.update F v (some (x, T)) y).isSome := fun y hy => by
    by_cases e : y = v
    · rw [e, Function.update_self]; rfl
    · rw [Function.update_of_ne e]; exact hy
  constructor
  · intro m y T' h'; rcases key m y T' h' with ⟨rfl, rfl, rfl⟩ | ⟨_, h'⟩
    exacts [h1, h.kind _ _ _ h']
  · intro m y T' h'; rcases key m y T' h' with ⟨rfl, rfl, rfl⟩ | ⟨_, h'⟩
    exacts [h2, h.ne _ _ _ h']
  · intro m y T' h'; rcases key m y T' h' with ⟨rfl, rfl, rfl⟩ | ⟨_, h'⟩
    exacts [h3, h.claim _ _ _ h']
  · intro m y T' h'; rcases key m y T' h' with ⟨rfl, rfl, rfl⟩ | ⟨_, h'⟩
    exacts [h4, h.offer _ _ _ h']
  · intro m y T' h'; rcases key m y T' h' with ⟨rfl, rfl, rfl⟩ | ⟨_, h'⟩
    exacts [h5, h.clean _ _ _ h']
  · intro m m' y y' T' T'' hne h' h''
    rcases key m y T' h' with ⟨rfl, rfl, rfl⟩ | ⟨_, k'⟩ <;> rcases key m' y' T'' h'' with ⟨rfl, rfl, rfl⟩ | ⟨_, k''⟩
    exacts [absurd rfl hne, h6 _ _ _ k'', (h6 _ _ _ k').symm, h.disj _ _ _ _ _ _ hne k' k'']
  · intro m y T' h' hl; rcases key m y T' h' with ⟨rfl, rfl, rfl⟩ | ⟨_, h'⟩
    exacts [h7 hl, h.lazy _ _ _ h' hl]
  · intro m y T' h' hl; rcases key m y T' h' with ⟨rfl, rfl, rfl⟩ | ⟨_, h'⟩
    · exact ⟨(h8 hl).1, fun h => some' _ ((h8 hl).2 h)⟩
    · have := h.middle _ _ _ h' hl; exact ⟨this.1, fun h => some' _ (this.2 h)⟩
/-- Lemma 7.1 -/
theorem Trade.keep (h : I.Trade P σ S P') (hN : I.NoGain P) (hq : I.Still P P' σ) (hF : I.FullSys P F)
    (h1 : ∀ m x T, F m = some (x, T) → σ m = m ∧ ∀ y, σ y ≠ y → Disjoint (S y) T)
    (h2 : ∀ x, σ x ≠ x → I.Soft P x → S (σ.symm x) = I.K x)
    (h3 : ∀ w, σ w ≠ w → I.Leader P w → P' w = {I.b w} → ∀ m x T, F m = some (x, T) → ¬ I.K w ⊂ T) : I.FullSys P' F := by
  have hP := hN.valid
  have hC := h.changes hP
  have two : ∀ m x T, F m = some (x, T) → ¬ I.Frozen P m ∧ (P m).card = 2 := fun m x T h => hP.two_goods m (hF.kind m x T h)
  have hm : ∀ m x T, F m = some (x, T) → P' m = P m := fun m x T h' => h.rest m (h1 m x T h').1
  -- the agent `x_m` is not in the trade
  have hx : ∀ m x T, F m = some (x, T) → P' x = P x := fun m x T h' => by
    refine h.rest x ?_
    by_contra hx
    have hc := hF.claim m x T h'
    have h2T : 2 ≤ T.card := (two m x T h').2 ▸ card_le_card (hF.offer_sub h').1
    have hd := (h1 m x T h').2 _ (h.symm_ne x hx)
    rcases h.kinds hN hq x hx with h3 | ⟨h3 | h3, h4, -⟩ | ⟨h3, h4, -⟩
    · obtain ⟨h4, ⟨g, h5, h6⟩, -⟩ := h3.1.claim T hc
      have h7 := h3.2
      rw [h.holding hN hq x hx] at h7
      rcases h7 with e | e <;> rw [e] at hd
      · exact disjoint_left.1 hd (mem_singleton_self _) h4
      · exact disjoint_left.1 hd h5 h6
    · rcases (h3.claim T).1 hc with rfl | rfl
      · simp at h2T
      · rw [h2 x hx h3] at hd
        exact disjoint_left.1 hd (I.mem_tab x).1.2.2.1 (I.mem_tab x).1.2.2.1
    · rw [(h3.claim T).1 hc] at h2T; simp at h2T
    · rcases (h3.claim T).1 hc with rfl | rfl
      · simp at h2T
      · rw [h4] at hd
        exact disjoint_left.1 hd (I.mem_tab x).1.2.2.1 (I.mem_tab x).1.2.2.1
  constructor
  · intro m x T h'
    have := hF.kind m x T h'
    unfold Lazy Middle at this ⊢; rwa [hm m x T h']
  · exact hF.ne
  · intro m x T h'; rw [hx m x T h']; exact hF.claim m x T h'
  · intro m x T h'
    rw [hm m x T h']
    refine (hF.offer m x T h').imp id fun ⟨e, he, e'⟩ => ⟨e, (h.J_iff hN hq e).2 ⟨fun y _ => (mem_J e).1 he y, fun y hy hg => ?_⟩, e'⟩
    exact disjoint_left.1 ((h1 m x T h').2 y hy) hg (by rw [e']; exact mem_insert_self _ _)
  · intro m x T h' y T' hy hT' hlt
    obtain ⟨h3', h4, h5⟩ := hC.clean hP m (two m x T h').1 T (hF.offer_sub h').2 (hF.clean m x T h') y T' hy hT' hlt
    refine h3 y (fun e => ?_) h3' h4 m x T h' (h5 ▸ hlt)
    rw [h.rest y e, h3'.2.1] at h4; exact I.ne_ab y (singleton_injective h4)
  · exact hF.disj
  · intro m x T h' hl
    refine hF.lazy m x T h' ?_
    unfold Lazy at hl ⊢; rwa [hm m x T h'] at hl
  · intro m x T h' hl
    have hl' : I.Middle P m := by unfold Middle at hl ⊢; rwa [hm m x T h'] at hl
    obtain ⟨h3, h4⟩ := hF.middle m x T h' hl'
    refine ⟨fun hx' => h3 ?_, fun hx' => h4 (by unfold Middle at hx' ⊢; rwa [hx m x T h'] at hx')⟩
    obtain ⟨h5, h6, i, h7, h8⟩ := hx'
    obtain ⟨j, h9, h10⟩ := hC.low_top hP i h7
    exact ⟨h5, by rw [← hx m x T h']; exact h6, j, h9, h10.trans h8⟩

end Core
end EFX.K4
