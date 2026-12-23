import Lean4k.S4.L4_1
/-! # Lemma 4.4: pair holders -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- an absolutely safe set is above every live admissible base -/
theorem safe_gt (q : A) (B B' : Finset G) (h : I.Adm q B) (hl : ¬ I.AbsSafe q B) (h' : B' ⊆ I.R q) (hs : I.AbsSafe q B') :
    I.Adm q B' ∧ I.phi q B < I.phi q B' := by
  have ha' : I.Adm q B' := Or.inr (Or.inr (Or.inl ⟨h', hs⟩))
  have h1 := (not_congr (I.safe_iff q (I.adm_sub q h))).1 hl
  have h2 := (I.safe_iff q h').1 hs
  have hp := I.piv_low q B
  have hp' : I.piv q B' = I.val q B' := by
    refine I.piv_eq q B' ?_
    rintro ⟨hL, e⟩
    have h4 := hL.1
    have hL' := hL.2
    have hc := I.nes4 q h4
    rw [I.val4 q h4 (subset_refl _), e, I.val_pair q hc.2.2.1] at h2
    simp only [aR, bR, cR, dR, if_true] at h2
    omega
  refine ⟨ha', I.phi_strict q B B' h ha' (by omega) ?_⟩
  rintro ⟨hm, _, e⟩
  have hb := I.bK q hm B' e
  have h4 := hm.1
  have N := I.num4 q h4
  rw [I.val4 q h4 (subset_refl _)] at h2
  simp only [aR, bR, cR, dR, if_true] at h2
  have : I.val q B' ≤ I.v q (I.c q) + I.v q (I.d q) := by
    rcases e with e | e
    · rw [e, val_single]; have := hm.2; omega
    · rw [e, I.val_K q h4]
  omega

theorem safe_pair (q : A) (h4 : ¬ I.Rank3 q) {x y : G} (hx : x ∈ I.R q) (hy : y ∈ I.R q) (hne : x ≠ y)
    (h : I.v q (I.a q) + I.v q (I.b q) + I.v q (I.c q) + I.v q (I.d q) ≤ 2 * (I.v q x + I.v q y)) : I.AbsSafe q {x, y} := by
  rw [I.safe_iff q (I.sub2 q hx hy), I.val_pair q hne, I.val4 q h4 (subset_refl _)]
  simp only [aR, bR, cR, dR, if_true]; exact h

/-- **Lemma 4.4 (b)** (a statement about one agent) -/
theorem lemma4_4b (q : A) (B : Finset G) (hq : I.Tab q B) (k : G) (hk : k ∈ B) :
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
  have fin : I.AbsSafe q {I.topE q B, k} → I.Adm q {I.topE q B, k} ∧ I.phi q B ≤ I.phi q {I.topE q B, k} ∧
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
    have := I.lemma4_4b q B hq k hk
    exact ⟨k, hk, h ▸ this.1, h ▸ this.2.2 hL⟩
  have hL' := hL.2
  have hlive := hq.2.1
  have fin : ∀ k ∈ B, I.AbsSafe q {e, k} → ∃ k ∈ B, I.Adm q {e, k} ∧ I.phi q B < I.phi q {e, k} := fun k hk hs =>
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

theorem free_of_card (P : State A G) (q : A) (h : 2 ≤ (P q).card) : I.Free P q := by
  rintro ⟨g, hg, _⟩; rw [hg] at h; simp at h

/-- **Lemma 4.4 (a)** -/
theorem lemma4_4a (P : State A G) (hP : I.Max2 P) (q : A) (hq : I.InQ P q) :
    I.Free P q ∧ (∀ g, ¬ I.IsEdge q (P q) {g}) ∧ I.tq P q ∉ J P ∧ (I.Locked q → Disjoint (I.E P q) (J P)) := by
  have hf := I.tab_facts q _ hq
  have hfree := I.free_of_card P q hf.2.2.1.ge
  have key : ∀ e ∈ I.R q \ P q, e ∈ J P → ¬ (e = I.topE q (P q) ∨ I.Locked q) := by
    intro e he heJ h
    obtain ⟨k, hk, ha, hphi⟩ := I.better_pair q _ hq e he h
    have := I.lemma4_1_card P hP q hfree {e, k} (by
      intro g hg
      rw [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      exacts [mem_union_right _ heJ, mem_union_left _ hk]) ha hphi
    have := card_le_two (a := e) (b := k); omega
  refine ⟨hfree, fun g hg => ?_, fun h => key _ hf.2.2.2.2.1 h (Or.inl rfl), fun hL => ?_⟩
  · have := (I.tab_edge q _ _ hq).1 hg
    have h2 := hf.2.2.2.1
    rw [← this] at h2; simp at h2
  · exact disjoint_left.2 fun e he heJ => key e he heJ (Or.inr hL)

end Core
end EFX.K4
