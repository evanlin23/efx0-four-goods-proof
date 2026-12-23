import Lean4k.S4.L4_3
/-! # Lemma 4.9: easy ends -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- a bundle of at most two goods, none of them needed, strictly contains no edge -/
theorem small_ok (P : State A G) (S : Finset G) (hc : S.card ≤ 2) (hn : ∀ g ∈ S, ¬ I.Needed P g) (j : A) (T : Finset G)
    (hE : I.IsEdge j (P j) T) : ¬ T ⊂ S := by
  intro hss
  have h1 := card_lt_card hss
  have h0 := card_pos.2 (I.edge_nonempty j _ T hE)
  obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T.card = 1)
  exact hn g (hss.1 (mem_singleton_self g)) ⟨j, hE⟩

/-- **Lemma 4.9.** (there is an agent, since otherwise there is no allocation) -/
theorem lemma4_9 [Nonempty A] (P : State A G) (hP : I.Max2 P) (h : ¬ I.HasSplit P) :
    (∃ i, I.Live P i) ∧ ∀ i, I.Live P i → I.Free P i → P i ≠ ∅ := by
  classical
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  -- owner maps from a map on J
  have ext : ∀ f : G → A, ∃ X : G → A, (∀ i, ∀ g ∈ P i, X g = i) ∧ ∀ g ∈ J P, X g = f g := by
    intro f
    refine ⟨fun g => if h : ∃ i, g ∈ P i then h.choose else f g, fun i g hg => ?_, fun g hg => ?_⟩
    · have h : ∃ i, g ∈ P i := ⟨i, hg⟩
      simp only [dif_pos h]; exact uh h.choose_spec hg
    · have h : ¬ ∃ i, g ∈ P i := fun ⟨i, hi⟩ => (mem_J P g).1 hg i hi
      simp only [dif_neg h]
  constructor
  · by_contra hl
    push Not at hl
    have noedge : ∀ j T, ¬ I.IsEdge j (P j) T := fun j T => I.no_edge_safe j _ T (by by_contra h; exact hl j h)
    obtain ⟨X, hX, _⟩ := ext fun _ => Classical.arbitrary A
    exact h ⟨X, hX, fun g _ ⟨_, _, i, hi⟩ => noedge i _ hi, fun i j T _ hE => absurd hE (noedge j T)⟩
  · intro o ho hof h0
    -- soft agents take one good of K_j each; take a map with the most goods taken
    let ok : (G → A) → Prop := fun f => ∀ g ∈ J P, f g = o ∨ (I.Soft P (f g) ∧ g ∈ I.K (f g) ∧ ∀ g' ∈ J P, f g' = f g → g' = g)
    let cnt : (G → A) → ℕ := fun f => ((J P).filter fun g => f g ≠ o).card
    have hne : (univ.filter ok).Nonempty := ⟨fun _ => o, by simp only [mem_filter, mem_univ, true_and]; exact fun g _ => Or.inl rfl⟩
    obtain ⟨f, hf, hmax⟩ := exists_max_image _ cnt hne
    simp only [mem_filter, mem_univ, true_and] at hf hmax
    obtain ⟨X, hX, hXJ⟩ := ext f
    refine h ⟨X, hX, fun g hg => ?_, fun i j T hij hE hss => ?_⟩
    · rw [hXJ g hg]
      rcases hf g hg with e | e
      · rw [e]; exact hof
      · exact e.1.2.1
    have hbund : ∀ i g, g ∈ (univ.filter fun g => X g = i) ↔ g ∈ P i ∨ (g ∈ J P ∧ f g = i) := by
      intro i g
      simp only [mem_filter, mem_univ, true_and]
      by_cases hg : g ∈ J P
      · rw [hXJ g hg]
        exact ⟨fun h => Or.inr ⟨hg, h⟩, fun h => h.elim (fun h => absurd h ((mem_J P g).1 hg i)) (·.2)⟩
      · have hg' := hg
        rw [mem_J] at hg'; push Not at hg'
        obtain ⟨k, hk⟩ := hg'
        rw [hX k g hk]
        exact ⟨fun h => Or.inl (h ▸ hk), fun h => h.elim (fun h => uh hk h) (fun h => absurd h.1 hg)⟩
    by_cases hio : i = o
    · subst hio
      have hTsub : ∀ g ∈ T, g ∈ J P ∧ f g = i := fun g hg => by
        rcases (hbund i g).1 (hss.1 hg) with h | h
        · rw [h0] at h; simp at h
        · exact h
      -- the rest strictly contains a soft edge
      have hK : ∃ j, I.Soft P j ∧ I.K j ⊆ T := by
        by_cases hs : I.Soft P j ∧ T = I.K j
        · exact ⟨j, hs.1, hs.2.ge⟩
        · obtain ⟨j', h1, h2⟩ := I.lemma4_3 P hP j T ⟨hE, hs⟩ fun g hg => (hTsub g hg).1
          exact ⟨j', h1, h2.1⟩
      obtain ⟨k, hk, hkT⟩ := hK
      have hki : k ≠ i := by rintro rfl; have := hk.2.2; rw [h0] at this; simp at this
      have hc : I.c k ∈ I.K k := by simp [K]
      have hcT := hTsub _ (hkT hc)
      have hnone : ∀ g ∈ J P, f g ≠ k := by
        intro g hg e
        rcases hf g hg with e' | e'
        · exact hki (e.symm.trans e')
        · rw [e] at e'
          exact hki (e.symm.trans (hTsub g (hkT e'.2.1)).2)
      have hok : ok (Function.update f (I.c k) k) := by
        intro g hg
        by_cases hgc : g = I.c k
        · subst hgc
          rw [Function.update_self]
          refine Or.inr ⟨hk, hc, fun g' hg' e => ?_⟩
          by_contra hne'
          rw [Function.update_of_ne hne'] at e
          exact hnone g' hg' e
        · rw [Function.update_of_ne hgc]
          rcases hf g hg with e | e
          · exact Or.inl e
          · refine Or.inr ⟨e.1, e.2.1, fun g' hg' e' => ?_⟩
            by_cases hgc' : g' = I.c k
            · subst hgc'
              rw [Function.update_self] at e'
              exact absurd e'.symm (hnone g hg)
            · rw [Function.update_of_ne hgc'] at e'; exact e.2.2 g' hg' e'
      have h1 := hmax _ hok
      have h2 : cnt f < cnt (Function.update f (I.c k) k) := by
        refine card_lt_card ⟨fun g hg => ?_, fun hsub => ?_⟩
        · simp only [mem_filter] at hg ⊢
          refine ⟨hg.1, ?_⟩
          by_cases hgc : g = I.c k
          · subst hgc; exact absurd hcT.2 hg.2
          · rw [Function.update_of_ne hgc]; exact hg.2
        · have := hsub (mem_filter.2 ⟨hcT.1, by rw [Function.update_self]; exact hki⟩)
          exact (mem_filter.1 this).2 hcT.2
      omega
    · by_cases hex : ∃ g ∈ J P, f g = i
      · obtain ⟨g, hg, hgi⟩ := hex
        have hs := (hf g hg).resolve_left fun e => hio (hgi.symm.trans e)
        rw [hgi] at hs
        have hsub : (univ.filter fun g => X g = i) ⊆ {I.b i, g} := by
          intro g' hg'
          rw [mem_insert, mem_singleton]
          rcases (hbund i g').1 hg' with h | h
          · rw [hs.1.2.2, mem_singleton] at h; exact Or.inl h
          · exact Or.inr (hs.2.2 g' h.1 h.2)
        refine I.small_ok P _ ((card_le_card hsub).trans card_le_two) (fun g' hg' => ?_) j T hE hss
        refine I.loose_not_needed P hP.valid g' ?_
        rcases (hbund i g').1 hg' with h | h
        exacts [Or.inr ⟨i, hs.1.2.1, h⟩, Or.inl h.1]
      · push Not at hex
        have : (univ.filter fun g => X g = i) = P i := by
          ext g; rw [hbund]; exact ⟨fun h => h.elim id fun h => absurd h.2 (hex g h.1), Or.inl⟩
        rw [this] at hss
        exact hP.valid.v3 i j T hij hE hss

/-- so every live agent is frozen, or in S, or in Q, or in U -/
theorem live_cases (P : State A G) (hP : I.TT P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (i : A) (hi : I.Live P i) :
    I.Frozen P i ∨ I.InS P i ∨ I.InQ P i ∨ I.InU P i := by
  by_cases hf : I.Frozen P i
  · exact Or.inl hf
  right
  have hne := card_pos.2 (nonempty_iff_ne_empty.2 (h0 i hi hf))
  by_cases h1 : (P i).card = 1
  · by_cases hs : I.Soft P i
    · exact Or.inr (Or.inr (Or.inl hs))
    · exact Or.inl ⟨hf, hi, h1, hs⟩
  · by_cases hl : I.Mild i ∧ P i = I.K i
    · exact Or.inr (Or.inr (Or.inr hl))
    · exact Or.inr (Or.inl (I.tab_of_live i _ (hP.adm i) (by omega) hi hl))

end Core
end EFX.K4
