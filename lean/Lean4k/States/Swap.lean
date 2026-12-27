import Lean4k.States.Scale
/-! # States: swapping one good (Lemma 3.2 and the second part of Lemma 3.3(c)) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem safe_pair (q : A) (h4 : ¬ I.Rank3 q) {x y : G} (hx : x ∈ I.R q) (hy : y ∈ I.R q) (hne : x ≠ y)
    (h : I.v q (I.a q) + I.v q (I.b q) + I.v q (I.c q) + I.v q (I.d q) ≤ 2 * (I.v q x + I.v q y)) : I.Safe q {x, y} := by
  rw [I.safe_iff q (I.sub2 q hx hy), I.val_pair q hne, I.val4 q h4 (subset_refl _)]
  simp only [aR, bR, cR, dR, if_true]; exact h

/-- for `k ∈ B` the pair `{t, k}` is admissible and not worse than `B` -/
theorem pair_adm (q : A) (B : Finset G) (hq : I.Tab q B) (k : G) (hk : k ∈ B) :
    I.Adm q {I.topE q B, k} ∧ I.phi q B ≤ I.phi q {I.topE q B, k} ∧ (¬ I.Locked q → I.phi q B < I.phi q {I.topE q B, k}) := by
  have hf := I.tab_facts q B hq
  have hn := I.tab_num q B hq
  have hB := hf.2.1
  have h4 := hq.1
  have hlive := hq.2.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 q h4
  have N := I.num4 q h4
  have hkR := hB hk
  have ht := (mem_sdiff.1 hf.2.2.2.2.1)
  have hne : I.topE q B ≠ k := fun e => ht.2 (e ▸ hk)
  have live := (not_congr (I.safe_iff q hB)).1 hlive
  rw [I.val4 q h4 (subset_refl _)] at live
  simp only [aR, bR, cR, dR, if_true] at live
  have fin : I.Safe q {I.topE q B, k} → I.Adm q {I.topE q B, k} ∧ I.phi q B ≤ I.phi q {I.topE q B, k} ∧
      (¬ I.Locked q → I.phi q B < I.phi q {I.topE q B, k}) := fun hs => by
    have := I.safe_gt q B _ hf.1 hlive (I.sub2 q ht.1 hkR) hs
    exact ⟨this.1, this.2.le, fun _ => this.2⟩
  rcases hq.2.2 with ⟨hL, hsub, hc, hv⟩ | ⟨hL, e⟩ | ⟨hL, e, hv⟩ | ⟨hL, e⟩
  · refine fin (I.safe_pair q h4 ht.1 hkR hne ?_)
    rw [(hn.2.2.2.2.2.2 hL).1]
    have hL' : I.v q (I.a q) < I.v q (I.b q) + I.v q (I.d q) → I.v q (I.b q) + I.v q (I.c q) ≤ I.v q (I.a q) + I.v q (I.d q) := fun h => by
      by_contra hc; exact hL ⟨h4, h, by omega⟩
    have ha := (I.subT3_iff q hB).1 hsub
    rw [I.val4 q h4 hB] at live hv
    rw [I.card4 q h4 hB] at hc
    have hd : I.v q (I.d q) ≤ I.v q k := by
      rcases (I.mem_R q k).1 hkR with rfl | rfl | rfl | rfl <;> omega
    by_cases kb : I.b q ∈ B <;> by_cases kc : I.c q ∈ B <;> by_cases kd : I.d q ∈ B <;>
      simp only [ha, kb, kc, kd, if_true, if_false] at live hv hc <;> omega
  · have hL' := hL.2
    have htop : I.topE q B = I.a q := by
      unfold topE; rw [if_neg]; intro h; have : I.a q ∈ B := by rw [h]; simp
      rw [e] at this; simp [n1, n3] at this
    rw [htop] at fin ⊢
    rw [e, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact fin (I.safe_pair q h4 (I.aR q) (I.bR q) n1 (by omega))
    · have ha : I.Adm q {I.a q, I.d q} := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hL, rfl⟩))))
      refine ⟨ha, (I.phi_eq_of_piv q _ _ hf.1 ha ?_).le, fun h => absurd hL h⟩
      rw [(I.piv_ad q _ ⟨hL, rfl⟩).1, I.piv_eq q B, e, I.val_pair q n5]
      · push_cast; rfl
      · rintro ⟨_, h⟩; have : I.a q ∈ B := by rw [h]; simp
        rw [e] at this; simp [n1, n3] at this
  · have hL' := hL.2
    have hna : I.a q ∉ B := by rw [e]; simp [n2, n3]
    have htop : I.topE q B = I.a q := by
      unfold topE; rw [if_neg]; intro h; exact hna (by rw [h]; simp)
    rw [htop] at fin ⊢
    rw [e, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact fin (I.safe_pair q h4 (I.aR q) (I.cR q) n2 (by omega))
    · have ha : I.Adm q {I.a q, I.d q} := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hL, rfl⟩))))
      have : I.phi q B < I.phi q {I.a q, I.d q} := by
        refine I.phi_strict q _ _ hf.1 ha ?_ ?_
        · rw [(I.piv_ad q _ ⟨hL, rfl⟩).1, I.piv_eq q B (fun h => hna (by rw [h.2]; simp)), e, I.val_pair q n6]; push_cast; omega
        · rintro ⟨hm, _⟩; have := hm.2.2; omega
      exact ⟨ha, this.le, fun _ => this⟩
  · have hL' := hL.2
    have htop : I.topE q B = I.b q := by unfold topE; rw [if_pos e]
    rw [htop] at fin ⊢
    rw [e, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact fin (I.safe_pair q h4 (I.bR q) (I.aR q) n7 (by omega))
    · have ha : I.Adm q {I.b q, I.d q} := by
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, card_pair n5, ?_⟩)))
        · rw [I.subT3_iff q (I.sub2 q (I.bR q) (I.dR q))]; simp [n1, n3]
        · rw [I.val_pair q n5]; exact hL'.1
      refine ⟨ha, (I.phi_eq_of_piv q _ _ hf.1 ha ?_).le, fun h => absurd hL h⟩
      rw [(I.piv_ad q _ ⟨hL, e⟩).1, I.piv_eq q, I.val_pair q n5]
      · push_cast; rfl
      · rintro ⟨_, h⟩; have : I.a q ∈ ({I.b q, I.d q} : Finset G) := by rw [h]; simp
        simp [n1, n3] at this

/-- if `t` or, for a locked agent, any good of `E` is available, there is a better pair -/
theorem better_pair (q : A) (B : Finset G) (hq : I.Tab q B) (e : G) (he : e ∈ I.R q \ B) (h : e = I.topE q B ∨ I.Locked q) :
    ∃ k ∈ B, I.Adm q {e, k} ∧ I.phi q B < I.phi q {e, k} := by
  have hf := I.tab_facts q B hq
  have h4 := hq.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 q h4
  have N := I.num4 q h4
  by_cases hL : I.Locked q
  swap
  · have h := h.resolve_right hL
    obtain ⟨k, hk⟩ := card_pos.1 (by rw [hf.2.2.1]; omega : 0 < B.card)
    have := I.pair_adm q B hq k hk
    exact ⟨k, hk, h ▸ this.1, h ▸ this.2.2 hL⟩
  have hL' := hL.2
  have hlive := hq.2.1
  have fin : ∀ k ∈ B, I.Safe q {e, k} → ∃ k ∈ B, I.Adm q {e, k} ∧ I.phi q B < I.phi q {e, k} := fun k hk hs =>
    ⟨k, hk, I.safe_gt q B _ hf.1 hlive (I.sub2 q (mem_sdiff.1 he).1 (hf.2.1 hk)) hs⟩
  obtain ⟨heR, heB⟩ := mem_sdiff.1 he
  rcases hq.2.2 with ⟨hL, _⟩ | ⟨_, eB⟩ | ⟨_, eB, hv⟩ | ⟨_, eB⟩
  · exact absurd ‹I.Locked q› hL
  · rcases (I.mem_R q e).1 heR with rfl | rfl | rfl | rfl
    · exact fin (I.b q) (by simp [eB]) (I.safe_pair q h4 (I.aR q) (I.bR q) n1 (by omega))
    · exact absurd (by simp [eB]) heB
    · exact fin (I.b q) (by simp [eB]) (I.safe_pair q h4 (I.cR q) (I.bR q) n10 (by omega))
    · exact absurd (by simp [eB]) heB
  · rcases (I.mem_R q e).1 heR with rfl | rfl | rfl | rfl
    · exact fin (I.c q) (by simp [eB]) (I.safe_pair q h4 (I.aR q) (I.cR q) n2 (by omega))
    · exact fin (I.c q) (by simp [eB]) (I.safe_pair q h4 (I.bR q) (I.cR q) n4 (by omega))
    · exact absurd (by simp [eB]) heB
    · exact absurd (by simp [eB]) heB
  · rcases (I.mem_R q e).1 heR with rfl | rfl | rfl | rfl
    · exact absurd (by simp [eB]) heB
    · exact fin (I.a q) (by simp [eB]) (I.safe_pair q h4 (I.bR q) (I.aR q) n7 (by omega))
    · exact fin (I.a q) (by simp [eB]) (I.safe_pair q h4 (I.cR q) (I.aR q) n8 (by omega))
    · exact absurd (by simp [eB]) heB


/-- **swapping one good**: `{t, k}` is admissible, and it is safe with the exceptions of the paper -/
theorem swap (q : A) (B : Finset G) (hq : I.Tab q B) (k : G) (hk : k ∈ B) :
    I.Adm q {I.topE q B, k} ∧ (I.Safe q {I.topE q B, k} ∨
      (I.Locked q ∧ ((B = {I.b q, I.d q} ∧ ({I.topE q B, k} : Finset G) = {I.a q, I.d q}) ∨
        (B = {I.a q, I.d q} ∧ ({I.topE q B, k} : Finset G) = {I.b q, I.d q}) ∨
        (B = {I.c q, I.d q} ∧ ({I.topE q B, k} : Finset G) = {I.a q, I.d q})))) := by
  have ha := (I.pair_adm q B hq k hk).1
  refine ⟨ha, ?_⟩
  by_contra hc
  push Not at hc
  have h4 := hq.1
  have N := I.num4 q h4
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := I.nes4 q h4
  have hB := I.tab_sub q B hq
  have hn := I.tab_num q B hq
  have htk : I.topE q B ≠ k := fun e => hn.2.2.2.2.1 (e ▸ hk)
  have hs := fun h => hc.1 (I.safe_pair q h4 hn.2.2.2.2.2.1 (hB hk) htk h)
  by_cases hL : I.Locked q
  · have hc' := hc.2 hL
    have hL' := hL.2
    rcases hq.2.2 with h | h | h | h
    · exact h.1 hL
    · have ht : I.topE q B = I.a q := by
        unfold topE; rw [if_neg]; rw [h.2]; intro e
        have : I.a q ∈ ({I.b q, I.d q} : Finset G) := by rw [e]; simp
        simp [n1, n3] at this
      rw [ht] at hs hc'
      rw [h.2, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hs (by omega)
      · exact hc'.1 h.2 rfl
    · have ht : I.topE q B = I.a q := by
        unfold topE; rw [if_neg]; rw [h.2.1]; intro e
        have : I.a q ∈ ({I.c q, I.d q} : Finset G) := by rw [e]; simp
        simp [n2, n3] at this
      rw [ht] at hs hc'
      rw [h.2.1, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hs (by omega)
      · exact hc'.2.2 h.2.1 rfl
    · have ht : I.topE q B = I.b q := by unfold topE; rw [if_pos h.2]
      rw [ht] at hs hc'
      rw [h.2, mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hs (by omega)
      · exact hc'.2.1 h.2 rfl
  · rcases ha with h | ⟨g, _, h⟩ | h | h | h | h
    · have := congrArg card h; rw [card_pair htk] at this; simp at this
    · have := congrArg card h; rw [card_pair htk] at this; simp at this
    · exact hc.1 h.2
    · have := (I.subT3_iff q (I.sub2 q hn.2.2.2.2.2.1 (hB hk))).1 h.1
      rw [(hn.2.2.2.2.2.2 hL).1] at this; simp at this
    · have h' := h.2; rw [(hn.2.2.2.2.2.2 hL).1] at h'
      have : I.a q ∈ I.K q := by rw [← h']; simp
      simp [K, n2, n3] at this
    · exact hL h.1

end Core
end EFX.K4
