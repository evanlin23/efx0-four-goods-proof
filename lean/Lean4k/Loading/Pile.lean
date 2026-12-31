import Lean4k.Loading.Landing
/-! # Section 6: Lemma 6.5 (pile) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {H : A → Finset G} {X : A → Finset G → Prop}
/-- Lemma 6.5 -/
theorem Loaded.pile_claim (h : I.Loaded P F s l H) (hN : I.NoGain P) (hTr : I.Tried P F s l X) (hs : I.Points P s) (T : Finset G) (hT : T ⊆ pile P H)
    (hmin : ∀ y T', I.Claim y (P y) T' → ¬ T' ⊂ T) (x : A) (hx : I.Claim x (P x) T) : I.Soft P x ∧ x ∉ l.L ∧ T = I.K x := by
  classical
  have hP := hN.valid
  have hJ : T ⊆ J P := fun g hg => ((mem_pile g).1 (hT hg)).1
  have hcl : ∀ z, I.Clean P z T := fun z y T' _ hT' => hmin y T' hT'
  have h2 : 2 ≤ T.card := by
    by_contra hlt
    have hne := card_pos.2 (I.claim_ne x _ T hx)
    obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
    exact hP.J_not_wanted g (hJ (mem_singleton_self g)) ⟨x, hx⟩
  have hdis : ∀ y, Disjoint T (I.gift P l y) := fun y => ((h.pile_gift y).mono_right hT).symm
  have hTP : ∀ z, T ∩ P z = ∅ := fun z => disjoint_iff_inter_eq_empty.1 <| disjoint_left.2 fun g h1 h2 => (mem_J g).1 (hJ h1) z h2
  have hone : ∀ y, T ≠ {I.b y} := fun y e => by rw [e] at h2; simp at h2
  -- `x` is not frozen
  have hf : ¬ I.Frozen P x := fun hf => by
    have hex : ∃ n, ¬ I.Frozen P ((nx s l)^[n] x) := by
      obtain ⟨n, -, hn⟩ := h.acyc x
      exact ⟨n, fun h' => hn (.inr h')⟩
    have h3 := Nat.find_spec hex
    have h4 := fun k => Nat.find_min (H := hex) (m := k)
    generalize Nat.find hex = n at h3 h4
    have ha : ∀ i, i < n → I.Frozen P ((nx s l)^[i] x) := fun i hi => not_not.1 (h4 i hi)
    have hn : 1 ≤ n := by
      by_contra hn
      obtain rfl : n = 0 := by omega
      exact h3 hf
    obtain ⟨σ, P', hA, ht, -, -, h5⟩ := h.load.walk_trade hP hs x _ n hn rfl (fun i hi => .inr (ha i hi))
      ((h.acyc x).inj n fun i hi => .inr (ha i hi)) h3 T (hJ.trans subset_union_right) ⟨T, .inl ⟨hx, rfl⟩⟩ (fun i _ => hdis _) (fun _ => hcl _)
      (fun _ e => absurd e (hone x))
      (fun i hi hl hb => by
        rw [Function.iterate_succ_apply'] at hl hb
        obtain ⟨h6, h7, -⟩ := h.load.gift_T1 hP hs _ (ha i hi)
        rw [← h6, hb] at h7
        exact absurd h7 (hP.no_want _ (.inl hl) _))
      (fun _ _ => by rw [hTP]; simp)
    have hzσ : σ ((nx s l)^[n] x) ≠ (nx s l)^[n] x := by rw [h5]; intro e; rw [← e] at h3; exact h3 hf
    have := (ht.full_two hN (hTr.still hA) _ hzσ (by rw [h5, Function.update_self]; exact hx) (by rw [Function.update_self]; exact h2)).1
    rw [h5] at this
    exact this.1.1 hf
  -- `x` is soft
  obtain ⟨hs1, hT'⟩ : I.Soft P x ∧ T = I.K x := by
    have hc := I.claim_hold x _ _ (hP.hold x) hx
    rcases hc.2.2.2 with h' | ⟨h3, h4, h5, -⟩
    · exact absurd (hcl x) (hN.own.three hP x T hf (hJ.trans subset_union_right) hc.1 h').2
    · exact ⟨⟨⟨hf, ⟨T, hx⟩, by rw [h4]; simp⟩, h3, h4⟩, h5⟩
  refine ⟨hs1, fun hxl => ?_, hT'⟩
  -- `x` is not loaded
  obtain ⟨n, ha, hz⟩ := h.acyc x
  have hn : 1 ≤ n := by
    by_contra hn
    obtain rfl : n = 0 := by omega
    exact hz (.inl hxl)
  have hinj := (h.acyc x).inj n ha
  have hcard : T.card = 2 := by rw [hT', I.card_K]
  obtain ⟨σ, P', hA, ht, h3, h4, h5⟩ := h.load.walk_trade hP hs x _ n hn rfl ha hinj (fun h' => hz (.inr h')) T (hJ.trans subset_union_right)
    ⟨T, .inl ⟨hx, rfl⟩⟩ (fun i _ => hdis _) (fun _ => hcl _) (fun _ e => absurd e (hone x))
    (fun i _ _ _ hK => by have := card_lt_card hK; rw [I.card_K] at this; omega) (fun _ _ => by rw [hTP]; simp)
  have hg : I.Follows P l σ (Function.update (I.gift P l) ((nx s l)^[n] x) T) := fun m hm hσ => by
    obtain ⟨i, hi, rfl⟩ := (h3 m).1 hσ
    have hi : i < n := lt_of_le_of_ne hi fun e => hz (.inl (e ▸ hm))
    refine ⟨by rw [h4 i hi, Function.iterate_succ_apply', nx, if_pos hm], Function.update_of_ne (fun e => ?_) _ _⟩
    have := hinj i n hi.le le_rfl e; omega
  obtain ⟨hR, h6⟩ := h.load.land_soft hN ht (hTr.still hA) hg x hxl hs1 ((h3 x).2 ⟨0, by omega, rfl⟩)
  obtain ⟨v₁, hv⟩ := h.load.walk hR
  obtain ⟨k, -, -, h7⟩ := h6 v₁ hv
  exact h.load.lands_J hP _ x h7 (hT' ▸ hJ)

end Core
end EFX.K4
