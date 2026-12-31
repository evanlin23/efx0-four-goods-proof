import Lean4k.Trades.Alone
/-! # Section 5: Lemma 5.4 (trades keep the state valid) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P P' : State A G} {σ : Equiv.Perm A} {S : A → Finset G}
/-- a set that is given consists of goods of the giver and leftover goods -/
theorem Trade.sub (h : I.Trade P σ S P') (y : A) (hy : σ y ≠ y) : S y ⊆ P y ∪ J P := by
  by_cases hf : I.Frozen P y
  · rw [(h.frozen y hy hf).1]; exact subset_union_left
  · exact h.free y hy hf
theorem Trade.symm_ne (_h : I.Trade P σ S P') (x : A) (hx : σ x ≠ x) : σ (σ.symm x) ≠ σ.symm x := fun e =>
  hx (by rw [Equiv.apply_symm_apply] at e; exact (Equiv.eq_symm_apply σ).1 e)
/-- (T2) for the receiver -/
theorem Trade.recv' (h : I.Trade P σ S P') (x : A) (hx : σ x ≠ x) : I.Receives P (σ.symm x) x (S (σ.symm x)) (S x) (P' x) := by
  have := h.recv _ (h.symm_ne x hx); rwa [Equiv.apply_symm_apply] at this
/-- the goods of a new holding are received, or they were in the old one and are not given -/
theorem Trade.mem (h : I.Trade P σ S P') (x : A) (g : G) (hg : g ∈ P' x) :
    (σ x ≠ x ∧ g ∈ S (σ.symm x)) ∨ (g ∈ P x ∧ (σ x = x ∨ g ∉ S x)) := by
  by_cases hx : σ x = x
  · rw [h.rest x hx] at hg; exact .inr ⟨hg, .inl hx⟩
  · rcases h.recv' x hx with ⟨_, e⟩ | ⟨_, e1, _, p, hp, hp', e⟩ | ⟨_, _, e⟩
    · exact .inl ⟨hx, e ▸ hg⟩
    · rw [e, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact .inl ⟨hx, by rw [e1]; simp⟩
      · exact .inr ⟨hp, .inr hp'⟩
    · exact .inl ⟨hx, e ▸ hg⟩

/-- Lemma 5.4, the first part -/
theorem Trade.changes (h : I.Trade P σ S P') (hP : I.Valid P) : I.Changes P P' := by
  have hhold : ∀ x, I.Hold x (P' x) ∧ (I.score x (P' x) < I.score x (P x) → I.Leader P x ∧ (P' x = {I.b x} ∨ P' x = I.K x)) := fun x => by
    by_cases hx : σ x = x
    · rw [h.rest x hx]; exact ⟨hP.hold x, fun h => absurd h (lt_irrefl _)⟩
    · rcases h.recv' x hx with ⟨hc, e⟩ | ⟨hm, _, _, p, hp, _, e⟩ | ⟨hl, e', e⟩
      · have := I.claim_hold x _ _ (hP.hold x) hc
        rw [← e] at this
        exact ⟨this.1, fun h => by rcases this.2.2.2 with h' | h' <;> omega⟩
      · have hk := I.mid_key x _ hm
        rcases hk.2.2 p hp with hs | hs
        · have hR := I.sub2 x (mem_sdiff.1 hk.1).1 (hm.1 hp)
          have hs' : I.score x (P' x) = 6 := by rw [e]; exact I.score_safe x _ hR hs
          exact ⟨by rw [e]; exact .inr (.inr (.inr (.inr ⟨hR, hs⟩))), fun h => by have := I.score_le x (P x); omega⟩
        · have hs' : I.score x (P' x) = 5 := by rw [e]; exact I.score_mid x _ hs
          exact ⟨by rw [e]; exact .inr (.inr (.inr (.inl hs))), fun h => by have := I.score_mid x _ hm; omega⟩
      · rw [e]
        refine ⟨?_, fun _ => ⟨hl, e'⟩⟩
        rcases e' with e' | e' <;> rw [e']
        · exact .inr (.inl ⟨_, I.bR x, rfl⟩)
        · exact .inr (.inr (.inl ⟨hl.1, rfl⟩))
  -- a good of `x` that is given by `z` to somebody else than `x`
  have hx1 : ∀ x y g, x ≠ y → σ x ≠ x → g ∈ S (σ.symm x) → g ∈ P y → (σ y = y ∨ g ∉ S y) → False := by
    intro x y g hxy hx h1 h2 h3
    have hz := h.symm_ne x hx
    rcases mem_union.1 (h.sub _ hz h1) with h4 | h4
    · obtain rfl := hP.toIsState.uniq h4 h2
      exact h3.elim hz (fun h => h h1)
    · exact (mem_J g).1 h4 y h2
  refine ⟨⟨fun x => (hhold x).1, fun x y hxy => disjoint_left.2 fun g h1 h2 => ?_⟩, fun x => (hhold x).2, fun x hl hb => ?_, fun g hg => ?_,
    fun g hg hlow => ?_⟩
  · rcases h.mem x g h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h.mem y g h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact disjoint_left.1 (h.disj _ _ (h.symm_ne x h3) (h.symm_ne y h5) fun e => hxy (σ.symm.injective e)) h4 h6
    · exact hx1 x y g hxy h3 h4 h5 h6
    · exact hx1 y x g hxy.symm h5 h6 h3 h4
    · exact hxy (hP.toIsState.uniq h3 h5)
  · have hx : σ x ≠ x := fun hx => by
      rw [h.rest x hx, hl.2.1] at hb; exact I.ne_ab x (singleton_injective hb)
    exact (h.fall x hx hl hb).2
  · obtain ⟨y, hy⟩ := hP.v1 g hg
    by_cases hx : σ y = y
    · exact ⟨y, by rw [h.rest y hx, hy]⟩
    · obtain ⟨h1, h2, _⟩ := h.frozen y hx ⟨g, hy, hg⟩
      rw [hy] at h2
      refine ⟨σ y, ?_⟩
      rcases h.recv y hx with ⟨_, e⟩ | ⟨hm, _⟩ | ⟨hl, _⟩
      · rw [e, h1, hy]
      · exact absurd h2 (hP.no_want _ (.inr hm) g)
      · exact absurd h2 (hP.no_want _ (.inl hl) g)
  · obtain ⟨i, hi, rfl⟩ := hlow
    obtain ⟨y, h3, h4, hy⟩ := hP.v3 i hi
    by_cases hx : σ y = y
    · exact ⟨y, h3, h4, by rw [h.rest y hx, hy]⟩
    · obtain ⟨h1, h2, h5⟩ := h.frozen y hx ⟨_, hy, hg⟩
      obtain ⟨h5, h6⟩ := h5 ⟨i, hi, hy⟩
      rw [hy] at h2 h6
      have e' : I.a i = I.a (σ y) := singleton_injective h6
      refine ⟨σ y, h5.1, e'.symm, ?_⟩
      rcases h.recv y hx with ⟨_, e⟩ | ⟨hm, _⟩ | ⟨hl, _⟩
      · rw [e, h1, hy]
      · exact absurd h2 (hP.no_want _ (.inr hm) _)
      · exact absurd h2 (hP.no_want _ (.inl hl) _)
/-- Lemma 5.4 -/
theorem Trade.valid (h : I.Trade P σ S P') (hP : I.Valid P) (hO : I.NoOwn P) : I.Valid P' := by
  have hC := h.changes hP
  refine hC.valid hP fun x hx h3 z T hz hT hlt => ?_
  have hx' : σ x ≠ x := fun e => hx (h.rest x e)
  have hy := h.symm_ne x hx'
  have hyx : σ (σ.symm x) = x := σ.apply_symm_apply x
  -- the new holding is the set that is given
  obtain ⟨e, h3'⟩ : P' x = S (σ.symm x) ∧ (S (σ.symm x)).card = 3 := by
    rcases h.recv' x hx' with ⟨hc, e⟩ | ⟨_, _, _, p, _, _, e⟩ | ⟨_, e' | e', e⟩
    · have := (I.claim_hold x _ _ (hP.hold x) hc).2.1
      exact ⟨e, by rw [← e] at this ⊢; omega⟩
    · have := card_le_two (a := I.key P x) (b := p); rw [e] at h3; omega
    · rw [e, e', card_singleton] at h3; omega
    · rw [e, e', I.card_K] at h3; omega
  rw [e] at hlt
  generalize σ.symm x = y at *
  have hf : ¬ I.Frozen P y := fun hf => by
    have ⟨g, hg, _⟩ := hf
    rw [(h.frozen y hy hf).1, hg] at h3'; simp at h3'
  have hsub := h.sub y hy
  by_cases hzy : z = y
  · subst hzy
    have hs1 : I.score z (P z) ≤ I.score z (P' z) := not_lt.1 fun h' => hf (hP.leader_frozen z (hC.drop z h').1)
    have hc := I.claim_hold z _ _ (hC.state.hold z) hT
    have hcard := card_lt_card hlt
    have hs2 : I.score z T ≤ I.score z (P z) := not_lt.1 fun h' => by
      have := (hO.three hP z T hf (hlt.1.trans hsub) hc.1 h').1; omega
    rcases hc.2.2.2 with h' | ⟨_, e1, _, e2⟩
    · omega
    · have hz3 : I.score z (P' z) = 3 := by rw [e1, I.score_b]
      rcases h.recv' z hy with ⟨hcl, e'⟩ | ⟨hm, _, _, p, hp, _, e'⟩ | ⟨hl, _⟩
      · rw [← e'] at hcl
        rcases (I.claim_hold z _ _ (hP.hold z) hcl).2.2.2 with h' | ⟨_, _, h', _⟩
        · omega
        · have := I.card_K z; rw [← h', e1] at this; simp at this
      · have := I.score_mid z _ hm; omega
      · exact hf (hP.leader_frozen z hl)
  · obtain ⟨hl, hb, rfl⟩ := hC.clean hP y hf (S y) hsub (h.clean y hy h3') z T hzy hT hlt
    have hzz : σ z ≠ z := fun e' => by
      rw [h.rest z e', hl.2.1] at hb; exact I.ne_ab z (singleton_injective hb)
    exact (h.fall z hzz hl hb).1 y hy hlt
/-- a valid state with the largest total score is one to which the lemmas of Section 5 apply -/
theorem noGain_of_max (hP : I.Valid P) (hmax : ∀ P', I.Valid P' → I.tot P' ≤ I.tot P) :
    I.NoGain P ∧ ∀ σ S P', I.Trade P σ S P' → I.tot P' ≤ I.tot P := by
  have hO : I.NoOwn P := fun m T hm hT hH hs hc => by
    have := own_valid hP m T hm hT hH hs hc
    exact absurd (hmax _ this.1) (not_le.2 this.2)
  exact ⟨⟨hP, hO⟩, fun σ S P' h => hmax P' (h.valid hP hO)⟩

end Core
end EFX.K4
