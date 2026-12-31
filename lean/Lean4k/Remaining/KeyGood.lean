import Lean4k.Remaining.Keep
import Lean4k.Loading.Landing
/-! # Section 7: Lemma 7.3 (key good of a leader) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {H : A → Finset G} {X : A → Finset G → Prop}
/-- the agents of a trade that follows a walk give their gifts to their blockers -/
theorem walk_follows {σ : Equiv.Perm A} {y : A} {n : ℕ} {S₀ : Finset G} (hz : ¬ I.Act P l ((nx s l)^[n] y))
    (h1 : ∀ x, σ x ≠ x ↔ ∃ i, i ≤ n ∧ x = (nx s l)^[i] y) (h2 : ∀ i, i < n → σ ((nx s l)^[i] y) = (nx s l)^[i + 1] y) :
    I.Follows P l σ (Function.update (I.gift P l) ((nx s l)^[n] y) S₀) := fun m hm hσ => by
  obtain ⟨i, hi, rfl⟩ := (h1 m).1 hσ
  have hi : i < n := lt_of_le_of_ne hi fun e => hz (.inl (e ▸ hm))
  exact ⟨by rw [h2 i hi, Function.iterate_succ_apply', nx, if_pos hm], Function.update_of_ne (fun e : (nx s l)^[i] y = (nx s l)^[n] y => hz (.inl (e ▸ hm))) _ _⟩
/-- Lemma 7.3 -/
theorem Ready.key_good (h : I.Ready P F s l H) (hF : I.Calm P F) (hT' : I.Tried P F s l X) (hs : I.Points P s) (w : A) (hw : I.Leader P w)
    (hR : ∀ z, I.Reach P s l w z → z ∉ l.R) (u : A) (hu : (P u).card ≤ 2) (T : Finset G) (hT : I.Claim w (P w) T) (hsub : T ⊆ P u ∪ J P)
    (hd : ∀ z, I.Reach P s l w z → I.Act P l z → Disjoint T (I.gift P l z)) (hdF : ∀ m x T', F m = some (x, T') → Disjoint T T') :
    I.b w ∉ J P := fun hbJ => by
  classical
  have hN := hF.noGain
  have hP := hN.valid
  have hwf := hP.leader_frozen w hw
  have hwL : w ∉ l.L := fun h' => h.load.not_frozen hP w h' hwf
  have hgw : I.gift P l w = P w := (h.load.gift_T1 hP hs w hwf).1
  obtain ⟨hbT, ⟨g, hgK, hgT⟩, -⟩ := hw.claim T hT
  obtain ⟨n, ha, hz⟩ := h.acyc w
  have hn : 1 ≤ n := by
    by_contra hn
    obtain rfl : n = 0 := by omega
    exact hz (.inr hwf)
  have hreach : ∀ i, i ≤ n → I.Reach P s l w ((nx s l)^[i] w) := fun i hi => ⟨i, fun j hj => ha j (by omega), rfl⟩
  obtain ⟨σ, P', hA, ht, h1, h2, h3⟩ := h.load.walk_trade hP hs w _ n hn rfl ha ((h.acyc w).inj n ha) (fun h' => hz (.inr h')) {I.b w}
    (singleton_subset_iff.2 (mem_union_right _ hbJ)) ⟨_, .inr (.inr ⟨hw, .inl rfl, rfl⟩)⟩
    (fun i hi => disjoint_singleton_left.2 (disjoint_left.1 (hd _ (hreach i hi.le) (ha i hi)) hbT)) (fun h' => by simp at h')
    (fun _ _ => ⟨u, T, hu, hsub, hT, fun i hi => hd _ (hreach i hi.le) (ha i hi)⟩)
    (fun i _ _ _ hK => by have := card_lt_card hK; rw [I.card_K] at this; simp at this)
    (fun _ _ => (card_le_card inter_subset_left).trans (by simp))
  have hg : I.Follows P l σ _ := walk_follows (S₀ := {I.b w}) hz h1 h2
  -- the trade contains no loaded agent
  have hnl : ∀ m, σ m ≠ m → m ∉ l.L := fun m hm hl => by
    have hR' : ∀ z, σ z ≠ z → z ∉ l.R := fun z hz => by obtain ⟨i, hi, rfl⟩ := (h1 z).1 hz; exact hR _ (hreach i hi)
    obtain ⟨r, h4, h5, -⟩ := h.load.land_chain hN ht (hT'.still hA) hg m hl (hR' m hm) hm (.inr h.small)
    exact hR' r h5 h4
  have hσw : σ w ≠ w := (h1 w).2 ⟨0, by omega, rfl⟩
  have e1 : σ w = nx s l w := h2 0 (by omega)
  have hσw' : σ (σ w) ≠ σ w := fun e => hσw (σ.injective e)
  have hsoft : ∀ x, σ x ≠ x → ¬ I.Soft P x := fun x hx h' => hnl x hx (h.small x h'.1)
  -- the agent after `w` is lazy
  have hlz : I.Lazy P (σ w) ∧ P' (σ w) = {I.a (σ w)} := by
    rcases ht.kinds hN (hT'.still hA) _ hσw' with h' | ⟨h' | h', -, h4, -⟩ | h'
    · obtain ⟨g', hg', -⟩ := id hwf
      have := (h.load.gift_T1 hP hs w hwf).2.1
      rw [hg', ← e1] at this
      exact absurd this (hP.no_want _ (.inl h'.1) _)
    · exact absurd h' (hsoft _ hσw')
    · exact ⟨h', h4⟩
    · exact absurd h'.1 (hsoft _ hσw')
  have hn1 : n = 1 := by
    by_contra hne
    have := ha 1 (by omega)
    change I.Act P l (nx s l w) at this
    rw [← e1] at this
    exact this.elim (hnl _ hσw') (hP.two_goods _ (.inl hlz.1)).1
  subst hn1
  have hz1 : (nx s l)^[1] w = σ w := e1.symm
  rw [hz1] at h3 ht
  have hall : ∀ x, σ x ≠ x → x = w ∨ x = σ w := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := (h1 x).1 hx
    interval_cases i
    exacts [.inl rfl, .inr hz1]
  have hP'w : P' w = {I.b w} := by
    rw [ht.holding hN (hT'.still hA) w hσw, show σ.symm w = σ w by rw [Equiv.symm_apply_eq]; exact h3.symm, Function.update_self]
  have hFS := hF.1.2
  -- all agents of `F` are still full
  have hkeep : I.FullSys P' F := by
    refine ht.keep hN (hT'.still hA) hFS (fun m x T' hm => ⟨?_, fun y hy => ?_⟩) (fun x hx h' => absurd h' (hsoft x hx)) (fun w' hw' hl' _ m x T' hm hK => ?_)
    · by_contra h'; exact hnl m h' (h.load.full m x T' hm).1
    · rcases hall y hy with rfl | rfl
      · rw [Function.update_of_ne (fun e => hσw e.symm), hgw]
        refine disjoint_left.2 fun g' h4 h5 => ?_
        rcases mem_union.1 ((hFS.offer_sub hm).2 h5) with h6 | h6
        · exact hwL (hP.toIsState.uniq h4 h6 ▸ (h.load.full m x T' hm).1)
        · exact (mem_J g').1 h6 _ h4
      · rw [Function.update_self]; exact disjoint_singleton_left.2 (disjoint_left.1 (hdF m x T' hm) hbT)
    · rcases hall w' hw' with rfl | rfl
      · exact disjoint_left.1 (hdF m x T' hm) hgT (hK.1 hgK)
      · exact hl'.not.2.2.1 hlz.1
  -- there is one lazy agent less
  refine absurd (hT'.lead hA hkeep) (not_le.2 (card_lt_card ⟨fun i hi => ?_, fun h' => ?_⟩))
  · have hi := (mem_filter.1 hi).2
    refine mem_filter.2 ⟨mem_univ i, ?_⟩
    by_cases hσi : σ i = i
    · unfold Lazy at hi ⊢; rwa [ht.rest i hσi] at hi
    · have h4 := I.card_K i
      rcases hall i hσi with rfl | rfl
      · rw [← hi.2, hP'w] at h4; simp at h4
      · exact hlz.1
  · have := (mem_filter.1 (h' (mem_filter.2 ⟨mem_univ (σ w), hlz.1⟩))).2
    have h4 := I.card_K (σ w)
    rw [← this.2, hlz.2] at h4; simp at h4

end Core
end EFX.K4
