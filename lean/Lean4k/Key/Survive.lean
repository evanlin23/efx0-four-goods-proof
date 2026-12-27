import Lean4k.Key.Defs
import Lean4k.Exchanges.Runs
/-! # Commits and the key: regular states with the largest key, and commits survive (Lemma 5.2) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem csys_none (P : State A G) : I.CSys P fun _ => none := ⟨by simp, by simp⟩

theorem nC_le_gam (P : State A G) (C : A → Option (A × G)) (h : I.CSys P C) : nC C ≤ I.gam P := by
  classical
  unfold gam; exact le_sup (f := nC) (mem_filter.2 ⟨mem_univ _, h⟩)

/-- there is a commit system with `γ` commits -/
theorem exists_csys (P : State A G) : ∃ C, I.CSys P C ∧ nC C = I.gam P := by
  classical
  obtain ⟨C, hC, e⟩ := exists_mem_eq_sup (univ.filter fun C => I.CSys P C) ⟨_, mem_filter.2 ⟨mem_univ _, I.csys_none P⟩⟩ nC
  refine ⟨C, (mem_filter.1 hC).2, ?_⟩
  unfold gam; rw [← e]

/-- there is a regular state with the largest key -/
theorem optimal_exists : ∃ P : State A G, I.Optimal P := by
  classical
  let X := {P : State A G // I.Regular P}
  let r : X → X → Prop := fun p q => I.KeyLt q.1 p.1
  have : Std.Irrefl r := ⟨fun p h => by simp only [r, KeyLt] at h; omega⟩
  have : IsTrans X r := ⟨fun p q s h h' => by simp only [r, KeyLt] at h h' ⊢; omega⟩
  have wf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨P, hP⟩ := I.regular_exists
  obtain ⟨m, _, hm⟩ := wf.has_min Set.univ ⟨⟨P, hP⟩, trivial⟩
  exact ⟨m.1, m.2, fun P' h hb => hm ⟨P', h⟩ trivial hb⟩

theorem Optimal.maximal {I : Core A G} {P : State A G} (h : I.Optimal P) : I.Maximal P :=
  ⟨h.reg, fun P' h' => not_lt.1 fun hb => h.max P' h' (Or.inl hb)⟩

/-- an edge with three goods in a commit: `B_x = {a_x}` and `B_m ∪ {e} = {b_x, c_x, d_x}` -/
theorem IsCommit.shape {I : Core A G} {P : State A G} (hP : I.Regular P) {m x : A} {e : G} (h : I.IsCommit P m x e) :
    P x = {I.a x} ∧ insert e (P m) = I.T3 x ∧ (insert e (P m)).card = 3 ∧ I.Free P m := by
  have hm : (P m).card = 2 ∧ I.Free P m := h.1.elim (fun h => ⟨h.card, h.free⟩) fun h => ⟨(h.facts hP).1, h.free⟩
  have hc : (insert e (P m)).card = 3 := by rw [card_insert_of_notMem ((mem_J P e).1 h.2.1 m), hm.1]
  have := (I.edges_c x _ _ (hP.adm x) h.2.2.2.1).2.2 hc
  exact ⟨this.2, this.1, hc, hm.2⟩

/-- **commits survive** -/
theorem commits_survive {P P' : State A G} (hP : I.Maximal P) {s : A → A} (hs : I.Succ P s) {cl : Prop} {r : ℕ} {y : ℕ → A} {H : ℕ → Finset G}
    (R : I.Run P s cl r y H P') (C : A → Option (A × G)) (hC : I.CSys P C)
    (h : ∀ m x e, C m = some (x, e) → (∀ j, j < r → y j ≠ m) ∧ (∀ j, j < r → Disjoint (H j) (insert e (P m))) ∧
      ∀ j, j < r → I.Leader P (y j) → H j = {I.b (y j)} → ¬ I.K (y j) ⊂ insert e (P m)) : I.CSys P' C := by
  refine ⟨fun m x e hc => ?_, hC.inj⟩
  have hR := hP.toRegular
  have st := hR.valid.toIsState
  have hM := (R.main hP hs).2.2
  have X := R.exchange hP hs
  have h0 := hC.com m x e hc
  obtain ⟨hx, hT, hcard, hfree⟩ := h0.shape hR
  obtain ⟨h1, he, hxm, hE, hno, hpl⟩ := h0
  obtain ⟨g1, g2, g3⟩ := h m x e hc
  have em : P' m = P m := R.out m g1
  have ex : P' x = P x := by
    refine R.out x fun j hj e' => ?_
    subst e'
    have hd := g2 j hj
    rw [hT] at hd
    have hb : I.b (y j) ∈ I.T3 (y j) := by simp [T3]
    have hK : I.c (y j) ∈ I.K (y j) ∧ I.c (y j) ∈ I.T3 (y j) := by simp [T3, K]
    rcases (hM j hj).1 with ⟨_, e | e⟩ | ⟨h' | h', _⟩ | ⟨h', _⟩
    · exact disjoint_left.1 hd (by rw [e]; exact mem_singleton_self _) hb
    · exact disjoint_left.1 hd (by rw [e]; exact hK.1) hK.2
    · exact I.ne_ab _ (singleton_injective (hx.symm.trans h'.2.2))
    · exact I.K_ne_single _ h'.1.1 _ (h'.2.symm.trans hx)
    · exact I.ne_ab _ (singleton_injective (hx.symm.trans h'.2.2))
  have hsub : insert e (P m) ⊆ P m ∪ J P := insert_subset (mem_union_right _ he) subset_union_left
  have hlz : ∀ z, P' z = P z → (I.Lazy P' z ↔ I.Lazy P z) := fun z e => by unfold Lazy; rw [e]
  have hpr : I.Pair P' m ↔ I.Pair P m := by unfold Pair Live; rw [hlz m em, em]
  refine ⟨by rw [hlz m em, hpr]; exact h1, ?_, hxm, by rw [em, ex]; exact hE, ?_, ?_⟩
  · refine (mem_J P' e).2 fun z hz => ?_
    rcases R.base hR z e hz with ⟨j, hj, _, h'⟩ | h'
    · exact disjoint_left.1 (g2 j hj) h' (mem_insert_self _ _)
    · exact (mem_J P e).1 he z h'.1
  · intro z T' hzm hE' hss
    rw [em] at hss
    by_cases hz : ∃ j, j < r ∧ y j = z
    swap
    · push Not at hz
      rw [R.out z hz] at hE'; exact hno z T' hzm hE' hss
    obtain ⟨j, hj, rfl⟩ := hz
    have h2 : T'.card = 2 := by
      have a1 := card_lt_card hss
      have a2 := card_pos.2 (I.edge_nonempty _ _ _ hE')
      by_contra hne
      obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T'.card = 1)
      exact I.not_needed P hR.valid m hfree g (hsub (hss.1 (mem_singleton_self g))) (X.need hR g _ hE')
    have notin : ∀ g ∈ T', g ∉ P (y j) := fun g hg hg' => by
      rcases mem_union.1 (hsub (hss.1 hg)) with h' | h'
      · exact hzm (I.unique_holder P st hg' h')
      · exact (mem_J P g).1 h' _ hg'
    rw [(hM j hj).2] at hE'
    have two : ∀ g : G, T' ≠ {g} := fun g e => by rw [e] at h2; simp at h2
    rcases (hM j hj).1 with ⟨hl, e | e⟩ | ⟨h', e, _⟩ | ⟨h', e⟩
    · rw [e, I.edge_b _ hl.1.1] at hE'
      rcases hE' with e' | e'
      · exact two _ e'
      · exact g3 j hj hl e (e'.1 ▸ hss)
    · rw [e, I.edge_lazy _ hl.1] at hE'; exact two _ hE'
    · have hm : I.Mild (y j) := h'.elim (·.1) (·.1)
      rw [e] at hE'
      obtain ⟨b1, g, hg⟩ := I.edge_mild_a _ T' hm hE' h2.ge
      rw [mem_inter] at hg
      rcases h' with h' | h'
      · exact notin _ b1 (by rw [h'.2.2]; exact mem_singleton_self _)
      · exact notin g hg.1 (by rw [h'.2]; exact hg.2)
    · rw [e, I.edge_lazy _ h'.1] at hE'; exact two _ hE'
  · intro hp ⟨hm, _, i, hi, hai⟩
    have hnl : ¬ I.Low P i := fun h' => hpl (hpr.1 hp) ⟨hm, hx, i, h', hai⟩
    have hne : P' i ≠ P i := fun e => hnl ⟨hi.1, by rw [← e]; exact hi.2⟩
    obtain ⟨j, hj, rfl⟩ := R.mem i hne
    rcases (hM j hj).1 with ⟨hl, _⟩ | ⟨h' | h', _⟩ | ⟨h', _⟩
    · have : y j = x := I.unique_holder P st (g := I.a x) (by rw [hl.2.1, hai]; exact mem_singleton_self _) (by rw [hx]; exact mem_singleton_self _)
      rw [this] at hne; exact hne ex
    exacts [hnl h'.low, hnl h'.low, hnl h'.low]

end Core
end EFX.K4
