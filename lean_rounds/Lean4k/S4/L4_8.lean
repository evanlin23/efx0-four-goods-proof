import Lean4k.S4.L4_5
/-! # Lemma 4.8 -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- **Lemma 4.8.** -/
theorem lemma4_8 (P : State A G) (hP : I.Max2 P) (p c : A) (hp : I.Soft P p) (hK : I.K p ⊆ J P) : ¬ I.Child P p c := by
  classical
  intro hc
  have hQ := hc.2.1.1
  have hcp : c ≠ p := hc.2.2.1
  have ht := I.child_top P p c hc
  rw [hp.2.2, mem_singleton] at ht
  have hL : ¬ I.Locked c := by
    intro hL
    have h := (hc.2.2.2.resolve_left fun h => h.1 hL).2
    have := I.E_card P c hQ; rw [h, hp.2.2] at this; simp at this
  obtain ⟨k, hk⟩ := card_pos.1 (by rw [I.inQ_card P c hQ]; omega : 0 < (P c).card)
  have key := I.lemma4_4b c _ hQ k hk
  have ht' : I.topE c (P c) = I.b p := ht
  rw [ht'] at key
  have hbp : I.b p ∈ P p := by rw [hp.2.2]; exact mem_singleton_self _
  have hcf := (I.lemma4_4a P hP c hQ).1
  let P' : State A G := fun x => if x = p then I.K p else if x = c then {I.b p, k} else P x
  have e1 : P' p = I.K p := if_pos rfl
  have e2 : P' c = {I.b p, k} := by simp only [P', if_neg hcp, if_true]
  have e3 : ∀ x, x ≠ p → x ≠ c → P' x = P x := fun x h h' => by simp only [P', if_neg h, if_neg h']
  have ch : ∀ i, P' i ≠ P i → i = p ∨ i = c := fun i hi => by
    by_contra h; push Not at h; exact hi (e3 i h.1 h.2)
  have hphi := I.phi_mild p hp.1
  have dJ : ∀ y, Disjoint (I.K p) (P y) := fun y => disjoint_left.2 fun g hg => (mem_J P g).1 (hK hg) y
  have dpc : Disjoint (I.K p) {I.b p, k} := disjoint_left.2 fun g hg hg' => by
    rw [mem_insert, mem_singleton] at hg'
    rcases hg' with rfl | rfl
    · exact disjoint_left.1 (dJ p) hg hbp
    · exact disjoint_left.1 (dJ c) hg hk
  have dc : ∀ y, y ≠ p → y ≠ c → Disjoint ({I.b p, k} : Finset G) (P y) := fun y h h' => disjoint_left.2 fun g hg hg' => by
    rw [mem_insert, mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact h (I.unique_holder P hP.valid.toIsState hg' hbp)
    · exact h' (I.unique_holder P hP.valid.toIsState hg' hk)
  refine I.free_exchange P P' hP (fun i hi => ?_) (fun i j hij => ?_) (fun i => ?_) (fun i => ?_) c (by rw [e2]; exact key.2.2 hL)
    (fun i hi => ?_) (fun i hi g hg => ?_)
  · rcases ch i hi with rfl | rfl
    exacts [hp.2.1, hcf]
  · by_cases hi : i = p
    · subst hi
      rw [e1]
      by_cases hj : j = c
      · subst hj; rw [e2]; exact dpc
      · rw [e3 j hij.symm hj]; exact dJ j
    · by_cases hi' : i = c
      · subst hi'
        rw [e2]
        by_cases hj : j = p
        · subst hj; rw [e1]; exact dpc.symm
        · rw [e3 j hj hij.symm]; exact dc j hj hij.symm
      · rw [e3 i hi hi']
        by_cases hj : j = p
        · subst hj; rw [e1]; exact (dJ i).symm
        · by_cases hj' : j = c
          · subst hj'; rw [e2]; exact (dc i hi hi').symm
          · rw [e3 j hj hj']; exact hP.valid.disj i j hij
  · by_cases hi : i = p
    · subst hi; rw [e1]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp.1, rfl⟩))))
    · by_cases hi' : i = c
      · subst hi'; rw [e2]; exact key.1
      · rw [e3 i hi hi']; exact hP.adm i
  · by_cases hi : i = p
    · subst hi; rw [e1, hp.2.2]; omega
    · by_cases hi' : i = c
      · subst hi'; rw [e2]; exact key.2.1
      · rw [e3 i hi hi']
  · rcases ch i hi with rfl | rfl
    · rw [e1]; exact card_le_two
    · rw [e2]; exact card_le_two
  · rcases ch i hi with rfl | rfl
    · rw [e1] at hg; exact Or.inl (hK hg)
    · rw [e2, mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      exacts [Or.inr ⟨p, hp.2.1, hbp⟩, Or.inr ⟨_, hcf, hk⟩]

end Core
end EFX.K4
