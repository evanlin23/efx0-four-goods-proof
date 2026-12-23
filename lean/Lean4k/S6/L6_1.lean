import Lean4k.S6.L6_3
import Lean4k.S6.Improve
/-! # Lemma 6.1: the cover of S -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- **Lemma 6.1**: a choice of options that cannot be extended covers S -/
theorem lemma6_1 (P : State A G) (C : A → Option A) (h : I.Ctx P C) (σ : A → Option (Arc A G)) (hσ : I.PCover P C σ)
    (hmax : ∀ o, I.InS P o → σ o = none → ∀ α, I.SArc P C o α → ¬ α.D ⊆ I.G0 P C σ) (o : A) (ho : I.InS P o) : (σ o).isSome := by
  classical
  by_contra hn
  have hn : σ o = none := by simpa using hn
  have hP := (h.toOptimal.max2 I)
  have hC := h.csys
  have nJ : ∀ {g i}, g ∈ J P → g ∉ P i := fun {g i} h => (mem_J P g).1 h i
  have G0J : I.G0 P C σ ⊆ I.GJ P C := filter_subset _ _
  have hU : ∀ {u x}, C u = some x → I.InU P u := fun h => Or.inr (hC.com _ _ h).1
  let hb : A → Finset G := fun i => (J P).filter fun g => (∃ α, σ i = some α ∧ g ∈ α.D) ∨ ∃ u x, C u = some x ∧ i = I.cend P u ∧ g ∈ I.cst P u x
  have mhb : ∀ i g, g ∈ hb i ↔ g ∈ J P ∧ ((∃ α, σ i = some α ∧ g ∈ α.D) ∨ ∃ u x, C u = some x ∧ i = I.cend P u ∧ g ∈ I.cst P u x) := by simp [hb]
  have hSU : ∀ i, I.InS P i → ∀ u x, C u = some x → i ≠ I.cend P u := fun i hi u x hu e => by
    rcases I.cend_eq_or P hP u with h | h
    · rw [h] at e; subst e
      exact I.dom_not_U P i (Or.inr (Or.inl hi)) (hU hu)
    · exact I.inS_not_Q P i hi (e ▸ h.1)
  have hroot : ∀ u x u' x', C u = some x → C u' = some x' → I.cend P u = I.cend P u' → u = u' := fun u x u' x' h h' e =>
    I.root_unique P hP.toTT u u' _ (I.desc_cend P hP u) (e ▸ I.desc_cend P hP u') (I.host_not_Q0 P u (Or.inr (hU h))) (I.host_not_Q0 P u' (Or.inr (hU h')))
  have key := I.lemma6_3' P hP (h.ns P h.tt) o (Or.inl ho) (I.G0 P C σ) hb (fun g hg => (mem_sdiff.1 (G0J hg)).1) ?_ ?_ ?_ ?_
    (univ.filter fun j => I.Soft P j ∧ C j = none) ?_
  · rcases key with ⟨α, hα, hD⟩ | ⟨α, hα, hD, hx⟩ | ⟨j, hj, hjN, _, hK⟩
    · exact hmax o ho hn α ⟨Or.inl hα, hD.trans G0J⟩ hD
    · have hne := I.cost_nonempty P hP o ho α (Or.inr hα)
      rcases hx with hx | hx
      · have : (C α.x).isSome := by
          simp only [mem_filter, mem_univ, true_and, not_and] at hx
          exact Option.isSome_iff_ne_none.2 (hx hα.1)
        exact hmax o ho hn α ⟨Or.inr ⟨hα, this⟩, hD.trans G0J⟩ hD
      · exact hne ((I.landing_cost P hP o (Or.inl ho) α hα).2.2.1.2 hx)
    · have : (C j).isSome := by
        simp only [mem_filter, mem_univ, true_and, not_and] at hjN
        exact Option.isSome_iff_ne_none.2 (hjN hj)
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 this
      exact I.K_ne_single j hj.1.1 _ ((hC.com j x hx).1.2.symm.trans hj.2.2)
  · -- every good of J is free or held
    intro g hg
    by_cases h1 : g ∈ I.comGoods P C
    · right
      have h1' := h1
      simp only [comGoods, mem_filter, mem_univ, true_and] at h1'
      obtain ⟨u, x, h2, h3⟩ := h1'
      exact ⟨I.cend P u, (mhb _ _).2 ⟨hg, Or.inr ⟨u, x, h2, rfl, h3⟩⟩⟩
    · by_cases h2 : ∃ i α, σ i = some α ∧ g ∈ α.D
      · obtain ⟨i, α, h2, h3⟩ := h2
        exact Or.inr ⟨i, (mhb _ _).2 ⟨hg, Or.inl ⟨α, h2, h3⟩⟩⟩
      · push Not at h2
        exact Or.inl (mem_filter.2 ⟨mem_sdiff.2 ⟨hg, h1⟩, h2⟩)
  · intro i hi
    rw [eq_empty_iff_forall_notMem]
    intro g hg
    rcases ((mhb _ _).1 hg).2 with ⟨α, h1, _⟩ | ⟨u, x, h1, e, _⟩
    · have hS := (hσ.ok i α h1).1
      have := I.root_unique P hP.toTT o i i hi Relation.ReflTransGen.refl (I.host_not_Q0 P o (Or.inl ho)) (I.host_not_Q0 P i (Or.inl hS))
      rw [this, h1] at hn; cases hn
    · have := I.root_unique P hP.toTT o u i hi (e ▸ I.desc_cend P hP u) (I.host_not_Q0 P o (Or.inl ho)) (I.host_not_Q0 P u (Or.inr (hU h1)))
      exact I.dom_not_U P o (Or.inr (Or.inl ho)) (this ▸ hU h1)
  · intro i hi
    obtain ⟨g, hg⟩ := nonempty_iff_ne_empty.2 hi
    rcases ((mhb _ _).1 hg).2 with ⟨α, h1, _⟩ | ⟨u, x, h1, e, _⟩
    · exact (hσ.ok i α h1).1.1
    · rw [e]; exact I.host_free P hP u (Or.inr (hU h1))
  · -- held bundles are fine
    intro i j T hij hE hss
    by_cases hc : ∃ u x, C u = some x ∧ i = I.cend P u
    · obtain ⟨u, x, hu, rfl⟩ := hc
      have hcom := hC.com u x hu
      refine hcom.2.1.2.2.2 j T hij.symm hE (lt_of_lt_of_le hss ?_)
      intro g hg
      rcases mem_union.1 hg with hg | hg
      · exact hcom.2.2.1 hg
      · rcases ((mhb _ _).1 hg).2 with ⟨α, h1, _⟩ | ⟨u', x', h1, e, h2⟩
        · exact absurd rfl (hSU _ (hσ.ok _ α h1).1 u x hu)
        · have := hroot u x u' x' hu h1 e
          subst this; rw [hu] at h1; cases h1
          exact (mem_sdiff.1 h2).1
    · have hc' : ∀ g ∈ hb i, ∃ α, σ i = some α ∧ g ∈ α.D := fun g hg => (((mhb _ _).1 hg).2).resolve_right fun ⟨u, x, h1, e, _⟩ => hc ⟨u, x, h1, e⟩
      cases hs : σ i with
      | none =>
        have : hb i = ∅ := eq_empty_iff_forall_notMem.2 fun g hg => by obtain ⟨α, h1, _⟩ := hc' g hg; rw [hs] at h1; cases h1
        rw [this, union_empty] at hss; exact hP.valid.v3 i j T hij hE hss
      | some α =>
        have hS := (hσ.ok i α hs).1
        have hA := (hσ.ok i α hs).2
        have hsub : hb i ⊆ α.D := fun g hg => by obtain ⟨α', h1, h2⟩ := hc' g hg; rw [hs] at h1; cases h1; exact h2
        have small : α.D.card ≤ 1 → False := fun h1 => by
          refine I.small_ok P (P i ∪ hb i) ?_ (fun g hg => I.not_needed P hP.valid i hS.1 g ?_) j T hE hss
          · have := card_union_le (P i) (hb i); have := card_le_card hsub; have := hS.2.2.1; omega
          · exact mem_union.2 ((mem_union.1 hg).imp id fun h => ((mhb _ _).1 h).1)
        rcases hA.1 with ⟨_, hD, ⟨_, hcl⟩ | ⟨q, _, _, _, _, a, ha, b, _, e⟩⟩ | ⟨hl, _⟩
        · rw [I.cend_one P hP i hS.2.2.1] at hcl
          refine hcl.2.2.2 j T hij.symm hE (lt_of_lt_of_le hss (union_subset ?_ (hsub.trans (hD ▸ inter_subset_left))))
          obtain ⟨b, hb'⟩ := card_eq_one.1 hS.2.2.1
          rw [hb', singleton_subset_iff]
          by_contra hbT
          have hTJ : α.T ⊆ J P := fun g hg => by
            rcases mem_union.1 (hcl.2.2.1 hg) with h | h
            · rw [hb', mem_singleton] at h; exact absurd (h ▸ hg) hbT
            · exact h
          obtain ⟨k, hk, hKk⟩ := I.lemma4_3 P hP _ _ hcl.2.1 hTJ
          refine hcl.2.2.2 k (I.K k) (fun e => hS.2.2.2 (e ▸ hk)) ?_ hKk
          rw [hk.2.2]; exact (I.edge_b k hk.1.1 _).2 (Or.inr ⟨rfl, Or.inl hk.1⟩)
        · refine small ((card_le_card (t := {b}) fun g hg => ?_).trans (by simp))
          rw [hD, e] at hg
          obtain ⟨h1, h2⟩ := mem_inter.1 hg
          rcases mem_insert.1 h1 with h1 | h1
          · exact absurd (h1 ▸ ha) (nJ h2)
          · exact h1
        · exact small (I.landing_cost P hP i (Or.inl hS) α hl).2.1
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    refine ⟨hj.1, fun e => ho.2.2.2 (e ▸ hj.1), eq_empty_iff_forall_notMem.2 fun g hg => ?_⟩
    rcases ((mhb _ _).1 hg).2 with ⟨α, h1, _⟩ | ⟨u, x, h1, e, _⟩
    · exact (hσ.ok j α h1).1.2.2.2 hj.1
    · rcases I.cend_eq_or P hP u with h' | h'
      · rw [h'] at e; rw [e, h1] at hj; cases hj.2
      · exact I.inU_not_Q P j (Or.inl hj.1) (e ▸ h'.1)

theorem frame_exists (P : State A G) (C : A → Option A) (h : I.Ctx P C) : Nonempty (I.Frame P C) := by
  classical
  have hP := (h.toOptimal.max2 I)
  let cnt : (A → Option (Arc A G)) → ℕ := fun σ => (univ.filter fun o => (σ o).isSome).card
  let Q : ℕ → Prop := fun n => ∃ σ, I.PCover P C σ ∧ cnt σ = n
  have h0 : Q 0 := ⟨fun _ => none, ⟨by simp, by simp⟩, by simp [cnt]⟩
  obtain ⟨σ, hσ, hs⟩ := Nat.findGreatest_spec (P := Q) (Nat.zero_le (Fintype.card A)) h0
  have hall : ∀ o, I.InS P o → (σ o).isSome := by
    refine I.lemma6_1 P C h σ hσ fun o ho hn α hα hD => ?_
    have hG : ∀ g ∈ α.D, ∀ o' α', σ o' = some α' → g ∉ α'.D := fun g hg => (mem_filter.1 (hD hg)).2
    have hc : I.PCover P C (Function.update σ o (some α)) := by
      refine ⟨fun o' α' h' => ?_, fun o1 o2 α1 α2 hne h1 h2 => ?_⟩
      · by_cases e : o' = o
        · subst e; rw [Function.update_self] at h'; cases h'; exact ⟨ho, hα⟩
        · rw [Function.update_of_ne e] at h'; exact hσ.ok o' α' h'
      · by_cases e1 : o1 = o <;> by_cases e2 : o2 = o
        · exact absurd (e1.trans e2.symm) hne
        · subst e1; rw [Function.update_self] at h1; cases h1; rw [Function.update_of_ne e2] at h2
          exact disjoint_left.2 fun g hg => hG g hg o2 α2 h2
        · subst e2; rw [Function.update_self] at h2; cases h2; rw [Function.update_of_ne e1] at h1
          exact disjoint_left.2 fun g hg hg' => hG g hg' o1 α1 h1 hg
        · rw [Function.update_of_ne e1] at h1; rw [Function.update_of_ne e2] at h2; exact hσ.disj o1 o2 α1 α2 hne h1 h2
    have hlt : cnt σ < cnt (Function.update σ o (some α)) := by
      refine card_lt_card ⟨fun i hi => ?_, fun hsub => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢
        by_cases e : i = o
        · subst e; simp
        · rwa [Function.update_of_ne e]
      · have := hsub (mem_filter.2 ⟨mem_univ o, by simp⟩)
        simp only [mem_filter, mem_univ, true_and, hn] at this; cases this
    have hle : cnt (Function.update σ o (some α)) ≤ Fintype.card A := card_le_univ _
    have := Nat.le_findGreatest (P := Q) hle ⟨_, hc, rfl⟩
    omega
  obtain ⟨F, _⟩ := I.frame_of_cover P hP C σ hσ hall
  exact ⟨F⟩

end Core
end EFX.K4
