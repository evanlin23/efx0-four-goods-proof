import Lean4k.Exch
import Lean4k.S4.L4_6
import Lean4k.S4.L4_7
import Lean4k.S5.L5_1
/-! # 5.3, 5.4: the exits -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem host_free (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) : I.Free P (I.cend P y) := by
  rcases hy with hy | hy
  · rw [I.cend_one P hP y hy.2.2.1]; exact hy.1
  · exact (I.cend_card P hP y hy).1

/-- every agent on a path that starts at `z` is a descendant of `z`, and in Q⁰ -/
theorem path_desc (P : State A G) (z : A) (l : List A) (h : List.IsChain (I.Child P) (z :: l)) (q : A) (hq : q ∈ l) :
    I.Desc P z q ∧ I.InQ0 P q := by
  induction l generalizing z with
  | nil => simp at hq
  | cons a l ih =>
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨Relation.ReflTransGen.single h.1, h.1.2.1⟩
    · have := ih a h.2 hq
      exact ⟨Relation.ReflTransGen.head h.1 this.1, this.2⟩

/-- the edge of an option lies in the base of one free agent of the zone together with `J` -/
theorem option_host (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsOption P y α) :
    ∃ o, I.Free P o ∧ I.Desc P y o ∧ α.x ≠ o ∧ α.T ⊆ P o ∪ J P ∧ I.Hard P α.x α.T := by
  rcases h.2.2 with ⟨_, hc⟩ | ⟨q, hq, hch, hne, hh, g, hg, g', hg', hT⟩
  · exact ⟨_, I.host_free P hP y hy, I.desc_cend P hP y, hc.1, hc.2.2.1, hc.2.1⟩
  · have := I.path_desc P _ _ hch q (List.mem_of_getLast? hq)
    refine ⟨q, (I.lemma4_4a P hP q this.2.1).1, (I.desc_cend P hP y).trans this.1, hne, ?_, hh⟩
    rw [hT]; intro z hz
    rw [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [mem_union_left _ hg, mem_union_right _ hg']

/-- **5.3** -/
theorem exits (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsOption P y α) :
    I.Hard P α.x α.T ∧ ¬ I.InU P α.x ∧ (α.D ≠ ∅ → I.Frozen P α.x ∨ I.InH P α.x) ∧
    (α.D ≠ ∅ → I.InH P α.x → ¬ I.Locked α.x ∧ I.a α.x ∈ α.T ∧ I.a α.x ∈ I.zone P y ∧ α.T.card = 2) := by
  obtain ⟨o, ho, hdo, hne, hT, hh⟩ := I.option_host P hP y hy α h
  have h2 : 2 ≤ α.T.card := by
    by_contra hc
    have h0 := card_pos.2 (I.edge_nonempty _ _ _ hh.1)
    obtain ⟨g, hg⟩ := card_eq_one.1 (by omega : α.T.card = 1)
    exact I.not_needed P hP.valid o ho g (hT (by rw [hg]; exact mem_singleton_self g)) ⟨α.x, hg ▸ hh.1⟩
  have hD : α.D ≠ ∅ → (α.T ∩ J P).Nonempty := fun hD => by rw [← h.2.1]; exact nonempty_iff_ne_empty.2 hD
  refine ⟨hh, I.hard_not_U P _ _ hh h2, fun hD' => ?_, fun hD' hH => ?_⟩
  · rcases I.hard_owner P hP.toTT _ _ hh h2 with h' | h' | h'
    · exact Or.inl h'
    · exact absurd h' (I.lemma4_7 P hP o α.x ho α.T hT hh (hD hD'))
    · right; by_contra hc; exact h.1 ⟨h', hc⟩
  · have hQ : I.InQ P α.x := by cases hH <;> assumption
    have h4 := I.lemma4_4a P hP _ hQ
    have hTE : α.T = I.E P α.x := (I.tab_edge _ _ _ hQ).1 hh.1
    have hL : ¬ I.Locked α.x := fun hL => by
      obtain ⟨g, hg⟩ := hD hD'
      rw [hTE] at hg
      exact disjoint_left.1 (h4.2.2.2 hL) (mem_inter.1 hg).1 (mem_inter.1 hg).2
    have ha : I.tq P α.x = I.a α.x := (I.tab_facts _ _ hQ).2.2.2.2.2.2 hL
    have hm : I.a α.x ∈ α.T := by rw [hTE, ← ha]; exact I.tq_mem P _ hQ
    refine ⟨hL, hm, ?_, by rw [hTE]; exact I.E_card P _ hQ⟩
    refine (I.mem_zone P y _).2 ⟨o, hdo, (mem_union.1 (hT hm)).resolve_right ?_⟩
    rw [← ha]; exact h4.2.2.1

/-- **5.4**: options and landings of agents of S have a cost -/
theorem cost_nonempty (P : State A G) (hP : I.Max2 P) (o : A) (ho : I.InS P o) (α : Arc A G)
    (h : I.IsOption P o α ∨ I.IsLanding P o α) : α.D ≠ ∅ := by
  have he := I.cend_one P hP o ho.2.2.1
  rcases h with h | h
  · intro hD
    obtain ⟨_, _, _, _, hT, hh⟩ := I.option_host P hP o (Or.inl ho) α h
    rcases h.2.2 with ⟨_, hc⟩ | ⟨q, _, _, _, _, g, _, g', hg', hT'⟩
    · rw [he] at hc
      have h2 := (I.claim_owner P hP.toTT o _ _ ho.1 hc).2
      have hsub : α.T ⊆ P o := fun g hg => (mem_union.1 (hc.2.2.1 hg)).resolve_right fun hJ => by
        have : g ∈ α.D := by rw [h.2.1]; exact mem_inter.2 ⟨hg, hJ⟩
        rw [hD] at this; simp at this
      have := card_le_card hsub; have := ho.2.2.1; omega
    · have : g' ∈ α.D := by rw [h.2.1, hT']; exact mem_inter.2 ⟨by simp, hg'⟩
      rw [hD] at this; simp at this
  · rcases h.2.2.2 with ⟨_, _, _, e⟩ | ⟨q, _, _, ⟨_, _, g, _, _, e⟩ | ⟨_, g, _, e, _⟩⟩
    · rw [e, he]; intro h0
      have hsub := sdiff_eq_empty_iff_subset.1 h0
      have := card_le_card hsub; have := I.K_card α.x h.1.1.1; have := ho.2.2.1; omega
    · rw [e]; exact singleton_ne_empty g
    · rw [e]; exact singleton_ne_empty g

end Core
end EFX.K4
