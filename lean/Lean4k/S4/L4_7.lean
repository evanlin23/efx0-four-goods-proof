import Lean4k.S4.L4_5
/-! # Lemma 4.7: who can receive an edge -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the improvement of an agent at {a} that is used in 4.7 -/
theorem pair_a (x : A) (T : Finset G) (hE : I.IsEdge x {I.a x} T) (g : G) (hg : g ∈ T) :
    I.Adm x {I.a x, g} ∧ I.phi x {I.a x} < I.phi x {I.a x, g} := by
  have hT := I.edge_sub x hE
  have hgR := hT hg
  have hga : I.a x ≠ g := by rintro rfl; exact disjoint_left.1 (I.edge_disj x hE) hg (mem_singleton_self _)
  have ha0 : I.Adm x {I.a x} := Or.inr (Or.inl ⟨_, I.aR x, rfl⟩)
  have hs : ¬ I.AbsSafe x {I.a x} := fun hs => I.no_edge_safe x _ T hs hE
  by_cases h3 : I.Rank3 x
  · refine I.safe_gt x _ _ ha0 hs (I.sub2 x (I.aR x) hgR) ?_
    have N := I.num3 x h3
    rw [I.safe_iff x (I.sub2 x (I.aR x) hgR), I.val_pair x hga, I.val3 x h3 (subset_refl _)]
    simp only [aR, bR, cR, if_true]
    have h3' : I.d x = I.c x := h3
    rcases (I.mem_R x g).1 hgR with rfl | rfl | rfl | h
    · exact absurd rfl hga
    · omega
    · omega
    · rw [h, h3']; omega
  · have N := I.num4 x h3
    have nes := I.nes4 x h3
    have safe : I.v x (I.b x) + I.v x (I.c x) + I.v x (I.d x) ≤ I.v x (I.a x) + 2 * I.v x g →
        I.Adm x {I.a x, g} ∧ I.phi x {I.a x} < I.phi x {I.a x, g} := fun h =>
      I.safe_gt x _ _ ha0 hs (I.sub2 x (I.aR x) hgR) (I.safe_pair x h3 (I.aR x) hgR hga (by omega))
    rcases (I.mem_R x g).1 hgR with rfl | rfl | rfl | rfl
    · exact absurd rfl hga
    · exact safe (by omega)
    · exact safe (by omega)
    · by_cases h1 : I.v x (I.b x) + I.v x (I.c x) < I.v x (I.a x) + I.v x (I.d x)
      · exact safe (by omega)
      by_cases h2 : I.v x (I.a x) < I.v x (I.b x) + I.v x (I.d x)
      · have hL : I.Locked x := ⟨h3, h2, by omega⟩
        have ha : I.Adm x {I.a x, I.d x} := Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hL, rfl⟩))))
        refine ⟨ha, I.phi_strict x _ _ ha0 ha ?_ ?_⟩
        · have := I.piv_low x {I.a x}
          rw [val_single] at this
          rw [(I.piv_ad x _ ⟨hL, rfl⟩).1]; omega
        · rintro ⟨hm, h, _⟩
          have := (I.bK x hm _ h).2.2.2
          rw [val_single] at this; omega
      · -- {b,c} is the only edge
        exfalso
        have hl : ¬ I.Light x := fun hl => by have := hl.2; omega
        have h := (I.edge_a x hl h3 T).1 hE
        have hna := (I.subT3_iff x hT).1 h.1
        rw [I.card4 x h3 hT, I.val4 x h3 hT] at h
        by_cases kb : I.b x ∈ T <;> by_cases kc : I.c x ∈ T <;> simp only [hna, hg, kb, kc, if_true, if_false] at h <;> omega

/-- **Lemma 4.7.** -/
theorem lemma4_7 (P : State A G) (hP : I.Max2 P) (o x : A) (ho : I.Free P o) (T : Finset G)
    (hT : T ⊆ P o ∪ J P) (hh : I.Hard P x T) (hJ : (T ∩ J P).Nonempty) : ¬ I.InS P x := by
  intro hS
  obtain ⟨g, hg⟩ := hJ
  obtain ⟨hgT, hgJ⟩ := mem_inter.1 hg
  have hTR := I.edge_sub x hh.1
  -- T is not a single good
  have h1 : T.card ≠ 1 := by
    intro h1
    obtain ⟨y, rfl⟩ := card_eq_one.1 h1
    rw [mem_singleton] at hgT; subst hgT
    exact hP.valid.v1 g hgJ ⟨x, hh.1⟩
  obtain ⟨u, hu⟩ := card_eq_one.1 hS.2.2.1
  have fin : ∀ {y : G}, P x = {y} → I.Adm x {y, g} → I.phi x {y} < I.phi x {y, g} → False := by
    intro y hy ha hphi
    have := I.lemma4_1_card P hP x hS.1 {y, g} (by
      intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [mem_union_left _ (by rw [hy]; exact mem_singleton_self _), mem_union_right _ hgJ]) ha (by rw [hy]; exact hphi)
    have := card_le_two (a := y) (b := g); omega
  have hE := hh.1
  have huR : u ∈ I.R x := hP.valid.sub x (by rw [hu]; exact mem_singleton_self _)
  rcases (I.mem_R x u).1 huR with rfl | rfl | rfl | rfl
  · rw [hu] at hE
    have := I.pair_a x T hE g hgT
    exact fin hu this.1 this.2
  · rw [hu] at hE
    by_cases h3 : I.Rank3 x
    · exact h1 (I.edge_low x _ T (Or.inr (Or.inr (Or.inr ⟨h3, rfl⟩))) hE)
    rcases (I.edge_b x h3 T).1 hE with h | ⟨h, hm | hs⟩
    · rw [h] at h1; simp at h1
    · exact hS.2.2.2 ⟨hm, hS.1, hu⟩
    · have N := I.num4 x h3
      have nes := I.nes4 x h3
      have hs' := hs.2
      rw [h, K, mem_insert, mem_singleton] at hgT
      have hbg : I.b x ≠ g ∧ g ∈ I.R x ∧ g ∈ I.T3 x ∧ I.v x (I.d x) ≤ I.v x g := by
        rcases hgT with rfl | rfl
        · exact ⟨nes.2.2.2.1, I.cR x, by simp [T3], by omega⟩
        · exact ⟨nes.2.2.2.2.1, I.dR x, by simp [T3], le_refl _⟩
      have hsub : ({I.b x, g} : Finset G) ⊆ I.T3 x := by
        intro z hz; rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [by simp [T3], hbg.2.2.1]
      have ha0 : I.Adm x {I.b x} := Or.inr (Or.inl ⟨_, I.bR x, rfl⟩)
      have ha : I.Adm x {I.b x, g} := Or.inr (Or.inr (Or.inr (Or.inl ⟨hsub, card_pair hbg.1, by rw [I.val_pair x hbg.1]; omega⟩)))
      refine fin hu ha (I.phi_strict x _ _ ha0 ha ?_ ?_)
      · have := I.piv_low x {I.b x}
        rw [val_single] at this
        rw [I.piv_eq x {I.b x, g}, I.val_pair x hbg.1]
        · push_cast; omega
        · rintro ⟨_, e⟩
          have h' : I.a x ∈ I.T3 x := hsub (by rw [e]; simp)
          simp [T3, nes] at h'
      · rintro ⟨hm, _⟩; have := hm.2.2; omega
  · exact h1 (I.edge_low x _ T (Or.inr (Or.inl hu)) hE)
  · exact h1 (I.edge_low x _ T (Or.inr (Or.inr (Or.inl hu))) hE)

end Core
end EFX.K4
