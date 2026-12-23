import Lean4k.S7.Stay
import Lean4k.S4.L4_9
/-! # One more commit; a soft agent that moves to K -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem comGoods_sub (P : State A G) (C : A → Option A) (hP : I.Max2 P) (hC : I.CSys P C) : I.comGoods P C ⊆ J P := fun g hg => by
  simp only [comGoods, mem_filter, mem_univ, true_and] at hg
  obtain ⟨u, x, h, hg⟩ := hg
  exact (Frame.commit_facts hP u x (hC.com u x h)).2.2.1 hg

theorem GJ_disj (P : State A G) (C : A → Option A) (u x : A) (h : C u = some x) (S : Finset G) (hS : S ⊆ I.GJ P C) : Disjoint (I.cst P u x) S :=
  disjoint_left.2 fun g hg hg' => (mem_sdiff.1 (hS hg')).2 (by simp only [comGoods, mem_filter, mem_univ, true_and]; exact ⟨u, x, h, hg⟩)

theorem T3_card (x : A) (h : ¬ I.Rank3 x) : (I.T3 x).card = 3 := by
  unfold T3
  rw [card_insert_of_notMem, card_pair (fun e => h e.symm)]
  simp only [mem_insert, mem_singleton, not_or]; exact ⟨I.ne_bc x, I.ne_bd x⟩

/-- one more commit is an improvement, for a state with the same (Φ,Σ) -/
theorem one_more (P P' : State A G) (C : A → Option A) (hO : I.Optimal P C) (hP' : I.TT P') (hPhi : I.Phi P = I.Phi P') (hSig : I.Sig P = I.Sig P')
    (hC : I.CSys P' C) (v x : A) (hv : C v = none) (hx : I.IsCommit P' v x)
    (hd : ∀ u y, C u = some y → Disjoint (I.cst P' u y) (I.cst P' v x)) : False := by
  classical
  refine hO.max P' (Function.update C v (some x)) hP' ⟨fun u y h => ?_, fun u u' y y' hne h h' => ?_⟩ (Or.inr ⟨hPhi, hSig, Or.inl ?_⟩)
  · by_cases e : u = v
    · subst e; rw [Function.update_self] at h; cases h; exact hx
    · rw [Function.update_of_ne e] at h; exact hC.com u y h
  · by_cases e : u = v <;> by_cases e' : u' = v
    · exact absurd (e.trans e'.symm) hne
    · subst e; rw [Function.update_self] at h; cases h; rw [Function.update_of_ne e'] at h'; exact (hd u' y' h').symm
    · subst e'; rw [Function.update_self] at h'; cases h'; rw [Function.update_of_ne e] at h; exact hd u y h
    · rw [Function.update_of_ne e] at h; rw [Function.update_of_ne e'] at h'; exact hC.disj u u' y y' hne h h'
  · unfold nC
    refine card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_cases e : i = v
      · subst e; simp
      · rwa [Function.update_of_ne e]
    · have := hsub (mem_filter.2 ⟨mem_univ v, by simp⟩)
      simp only [mem_filter, mem_univ, true_and, hv] at this; cases this

/-- a soft uncommitted agent `v` moves to `K_v ⊆ G`: the new state is in TT*, with the same Φ and Σ, and the commits stay -/
theorem soft_to_lazy (P : State A G) (C : A → Option A) (hP : I.Max2 P) (v : A) (hv : I.Soft P v) (hc : C v = none)
    (hK : I.K v ⊆ I.GJ P C) (hcg : I.comGoods P C ⊆ J P) : ∃ P' : State A G, P' v = I.K v ∧ (∀ i, i ≠ v → P' i = P i) ∧ I.TT P' ∧ I.Phi P = I.Phi P' ∧ I.Sig P = I.Sig P' ∧
      I.Quiet P P' C := by
  classical
  have hKJ : I.K v ⊆ J P := fun g hg => (mem_sdiff.1 (hK hg)).1
  let P' : State A G := Function.update P v (I.K v)
  have e1 : P' v = I.K v := Function.update_self ..
  have e2 : ∀ i, i ≠ v → P' i = P i := fun i hi => Function.update_of_ne hi ..
  have ch : ∀ i, P' i ≠ P i → i = v := fun i hi => by by_contra h; exact hi (e2 i h)
  have hm := I.phi_mild v hv.1
  have hphi : ∀ i, I.phi i (P' i) = I.phi i (P i) := fun i => by
    by_cases e : i = v
    · subst e; rw [e1, hv.2.2, hm.2.1, hm.2.2]
    · rw [e2 i e]
  have ha : ∀ i, I.Adm i (P' i) := fun i => by
    by_cases e : i = v
    · subst e; rw [e1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv.1, rfl⟩))))
    · rw [e2 i e]; exact hP.adm i
  have dK : ∀ i, Disjoint (I.K v) (P i) := fun i => disjoint_left.2 fun g hg => (mem_J P g).1 (hKJ hg) i
  have hst : I.IsState P' := ⟨fun i => I.adm_sub i (ha i), fun i j hij => by
    by_cases e : i = v <;> by_cases e' : j = v
    · exact absurd (e.trans e'.symm) hij
    · subst e; rw [e1, e2 j e']; exact dK j
    · subst e'; rw [e1, e2 i e]; exact (dK i).symm
    · rw [e2 i e, e2 j e']; exact hP.valid.disj i j hij⟩
  have hval : I.Valid P' := I.lemma3_2 P P' hP.valid hst hP.adm ha (fun i => (hphi i).ge) (fun g hg => by
      by_cases h : g ∈ J P
      · exact Or.inl h
      · rw [mem_J] at h; push Not at h
        obtain ⟨i, hi⟩ := h
        have : i = v := ch i fun e => (mem_J P' g).1 hg i (e ▸ hi)
        exact Or.inr ⟨i, this ▸ hv.2.1, hi⟩)
    (fun i hi _ g hg => by rw [ch i hi, e1] at hg; exact Or.inl (hKJ hg))
    (fun i j T _ hi h3 => by rw [ch i hi, e1, I.K_card v hv.1.1] at h3; omega)
  have lowE : ∀ i, I.Low P' i ↔ I.Low P i := fun i => by
    by_cases hmi : I.Mild i
    · have h1 := (I.phi_low i hmi _ (ha i)).1; have h2 := (I.phi_low i hmi _ (hP.adm i)).1
      rw [hphi i] at h1
      exact ⟨fun h => ⟨hmi, h2.2 (h1.1 h.2)⟩, fun h => ⟨hmi, h1.2 (h2.1 h.2)⟩⟩
    · exact ⟨fun h => absurd h.1 hmi, fun h => absurd h.1 hmi⟩
  have hTT : I.TT P' := I.lemma3_1 P P' hP.toTT hval ha (I.tops_of_free P P' hP.toTT fun i hi => by rw [ch i hi]; exact hv.2.1)
    fun i hi hn => absurd ((lowE i).1 hi) hn
  have hZ : ¬ I.ZU P v := fun hz => (I.zt_facts' P v hz.1).1 (Or.inl hv)
  refine ⟨P', e1, e2, hTT, ?_, ?_, ⟨fun m hne => ?_, fun u hu => ?_, fun g hg => ?_, fun f hz hne => ?_, fun f hz hb => ?_⟩⟩
  · unfold Phi; congr 1; ext i
    simp only [mem_filter, mem_univ, true_and]
    have := lowE i; unfold Low at this; unfold High
    by_cases hmi : I.Mild i
    · simp only [hmi, true_and] at this ⊢; rw [← not_lt, ← not_lt, not_iff_not]; exact this.symm
    · simp [hmi]
  · unfold Sig; exact sum_congr rfl fun i _ => (hphi i).symm
  · obtain rfl := ch m hne; exact Or.inl ⟨Or.inl hv, Or.inr (Or.inr e1)⟩
  · exact e2 u fun e => by subst e; rw [hc] at hu; cases hu
  · rw [mem_J]; intro i hi
    have hgJ : g ∈ J P := hcg hg
    by_cases e : i = v
    · subst e; rw [e1] at hi; exact (mem_sdiff.1 (hK hi)).2 hg
    · rw [e2 i e] at hi; exact (mem_J P g).1 hgJ i hi
  · exact absurd (ch f hne ▸ hz) hZ
  · have : f = v := ch f (by rw [hb, hz.1.2]; exact fun e => I.ne_ab f (singleton_injective e).symm)
    exact absurd (this ▸ hz) hZ

end Core
end EFX.K4
