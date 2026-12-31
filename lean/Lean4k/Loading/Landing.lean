import Lean4k.Loading.Trade
/-! # Section 6: Lemma 6.4 (landing) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P P' : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {σ : Equiv.Perm A} {S : A → Finset G}
/-- Lemma 6.4(a) -/
theorem Load.lands_unique (h : I.Load P F s l) (hP : I.Valid P) (m m' j : A) (hm : I.Lands P l m j) (hm' : I.Lands P l m' j) : m = m' := by
  obtain ⟨g, h1, h2⟩ := not_disjoint_iff.1 (h.meets m hm.1)
  rw [h.land_eq hP m j hm, ← h.land_eq hP m' j hm'] at h1
  rcases mem_union.1 (h.sub m' hm'.1 h1) with h3 | h3
  · exact hP.toIsState.uniq h2 h3
  · exact absurd h2 ((mem_J g).1 h3 m)
theorem Load.lands_out (h : I.Load P F s l) (hP : I.Valid P) (m j v : A) (hm : I.Lands P l m j) (hv : v ∉ l.L) : ¬ I.K j ⊆ P v ∪ J P := fun hK => by
  obtain ⟨g, h1, h2⟩ := not_disjoint_iff.1 (h.meets m hm.1)
  rw [h.land_eq hP m j hm] at h1
  rcases mem_union.1 (hK h1) with h3 | h3
  · exact hv (hP.toIsState.uniq h2 h3 ▸ hm.1)
  · exact absurd h2 ((mem_J g).1 h3 m)
theorem Load.lands_J (h : I.Load P F s l) (hP : I.Valid P) (m j : A) (hm : I.Lands P l m j) : ¬ I.K j ⊆ J P := fun hK => by
  obtain ⟨g, h1, h2⟩ := not_disjoint_iff.1 (h.meets m hm.1)
  rw [h.land_eq hP m j hm] at h1
  exact absurd h2 ((mem_J g).1 (hK h1) m)

/-- every loaded agent of the trade gives its gift to its blocker -/
def Follows (I : Core A G) (P : State A G) (l : Ld A G) (σ : Equiv.Perm A) (S : A → Finset G) : Prop :=
  ∀ m ∈ l.L, σ m ≠ m → σ m = l.x m ∧ S m = I.gift P l m

/-- Lemma 6.4(b) -/
theorem Load.land_chain (h : I.Load P F s l) (hN : I.NoGain P) (ht : I.Trade P σ S P') (hq : I.Still P P' σ) (hg : I.Follows P l σ S) (m : A) (hm : m ∈ l.L)
    (hr : m ∉ l.R) (hσ : σ m ≠ m) (hsm : I.Small P m ∨ ∀ i, I.Small P i → i ∈ l.L) :
    ∃ r ∈ l.R, σ r ≠ r ∧ I.Soft P r ∧ Relation.TransGen (I.Lands P l) m r := by
  -- one step
  have step : ∀ m ∈ l.L, m ∉ l.R → σ m ≠ m → I.Lands P l m (l.x m) ∧ σ (l.x m) ≠ l.x m := fun m hm hr hσ => by
    obtain ⟨e, h1⟩ := hg m hm hσ
    rw [gift_load hm hr] at h1
    have hc := h.claim m hm
    have h2 := hN.valid.two m (h.not_frozen hN.valid m hm) _ _ hc (h.sub m hm)
    have h3 := ht.full_two hN hq m hσ (by rw [e, h1]; exact hc) (by rw [h1]; exact h2)
    rw [e] at h3
    exact ⟨⟨hm, hr, rfl, h3.1⟩, fun h' => hσ (σ.injective (by rw [e]; exact h'))⟩
  have small : ∀ n, ∀ m ∈ l.L, l.rk m = n → m ∉ l.R → σ m ≠ m → I.Small P m →
      ∃ r ∈ l.R, σ r ≠ r ∧ I.Soft P r ∧ Relation.TransGen (I.Lands P l) m r := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro m hm hn hr hσ hs
      obtain ⟨h1, h2⟩ := step m hm hr hσ
      obtain ⟨h3, h4⟩ := h.order m hm hs h1.2.2.2
      by_cases hr' : l.x m ∈ l.R
      · exact ⟨_, hr', h2, h1.2.2.2, .single h1⟩
      · obtain ⟨r, h5, h6, h7, h8⟩ := ih _ (hn ▸ h4) _ h3 rfl hr' h2 h1.2.2.2.1
        exact ⟨r, h5, h6, h7, .head h1 h8⟩
  rcases hsm with hs | hs
  · exact small _ m hm rfl hr hσ hs
  · obtain ⟨h1, h2⟩ := step m hm hr hσ
    by_cases hr' : l.x m ∈ l.R
    · exact ⟨_, hr', h2, h1.2.2.2, .single h1⟩
    · obtain ⟨r, h5, h6, h7, h8⟩ := small _ _ (hs _ h1.2.2.2.1) rfl hr' h2 h1.2.2.2.1
      exact ⟨r, h5, h6, h7, .head h1 h8⟩

/-- Lemma 6.4(c). The agent before `j` on the walk in (L5) is `(nx s l)^[k] v₁`. -/
theorem Load.land_soft (h : I.Load P F s l) (hN : I.NoGain P) (ht : I.Trade P σ S P') (hq : I.Still P P' σ) (hg : I.Follows P l σ S) (j : A) (hj : j ∈ l.L)
    (hs : I.Soft P j) (hσ : σ j ≠ j) : l.R.Nonempty ∧ ∀ v₁, I.L5 P s l v₁ → ∃ k, (∀ i, i ≤ k → I.Act P l ((nx s l)^[i] v₁)) ∧
      (nx s l)^[k + 1] v₁ = j ∧ I.Lands P l ((nx s l)^[k] v₁) j := by
  by_cases hr : j ∈ l.R
  · refine ⟨⟨j, hr⟩, fun v₁ h5 => ?_⟩
    obtain ⟨k, h1, h2, h3⟩ := h5.2 j hr
    obtain ⟨j₀, h4, h5, h6⟩ := h3 hs
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact ⟨k, fun i hi => h1 i (by omega), h2, h2 ▸ h6 k (by omega) (by omega)⟩
  · obtain ⟨r, h1, h2, h3, h4⟩ := h.land_chain hN ht hq hg j hj hr hσ (.inl hs.1)
    refine ⟨⟨r, h1⟩, fun v₁ h5 => ?_⟩
    obtain ⟨k, k1, k2, k3⟩ := h5.2 r h1
    obtain ⟨j₀, h5, h6, h7⟩ := k3 h3
    -- we go back on the walk from `r`
    have back : ∀ m i, j₀ < i → i ≤ k → I.Soft P m → I.Lands P l m ((nx s l)^[i] v₁) → ∃ i', j₀ < i' ∧ i' < k ∧ (nx s l)^[i'] v₁ = m := by
      intro m i hi hik hm hl
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have e := h.lands_unique hN.valid _ _ _ (h7 i (by omega) (by omega)) hl
      exact ⟨i, lt_of_le_of_ne (by omega) fun e' => h6 (by rw [e', e]; exact hm), by omega, e⟩
    have all : ∀ m, Relation.TransGen (I.Lands P l) m r → I.Soft P m → ∃ i', j₀ < i' ∧ i' < k ∧ (nx s l)^[i'] v₁ = m := by
      intro m hm
      induction hm using Relation.TransGen.head_induction_on with
      | single h => exact fun hs => back _ k h5 le_rfl hs (k2 ▸ h)
      | head h _ ih =>
        intro hs
        obtain ⟨i, i1, i2, i3⟩ := ih h.2.2.2
        exact back _ i i1 i2.le hs (i3 ▸ h)
    obtain ⟨i, i1, i2, i3⟩ := all j h4 hs
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact ⟨i, fun i' hi' => k1 i' (by omega), i3, i3 ▸ h7 i (by omega) (by omega)⟩

end Core
end EFX.K4
