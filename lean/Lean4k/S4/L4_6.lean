import Lean4k.S4.L4_5
/-! # 4.6: chains and zones -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem nextC_some (P : State A G) (z c : A) (h : I.nextC P z = some c) : I.Child P z c ∧ I.E P c = P z := by
  unfold nextC at h
  split_ifs at h with hex
  · rw [Option.some.injEq] at h; rw [← h]; exact hex.choose_spec

theorem nextC_none (P : State A G) (z : A) : I.nextC P z = none ↔ ¬ ∃ c, I.Child P z c ∧ I.E P c = P z := by
  unfold nextC; split_ifs with h <;> simp [h]

theorem chain_wf (P : State A G) (hP : I.Max2 P) : WellFounded fun x y => Relation.TransGen (I.Child P) y x := by
  have : Std.Irrefl fun x y => Relation.TransGen (I.Child P) y x := ⟨fun q => I.lemma4_5b P hP q⟩
  have : IsTrans A fun x y => Relation.TransGen (I.Child P) y x := ⟨fun _ _ _ h h' => h'.trans h⟩
  exact Finite.wellFounded_of_trans_of_irrefl _

theorem chainEnd_exists (P : State A G) (hP : I.Max2 P) (u : A) : ∃ z, I.ChainEnd P u z := by
  induction u using (I.chain_wf P hP).induction with
  | _ u ih =>
    cases h : I.nextC P u with
    | none => exact ⟨u, Relation.ReflTransGen.refl, h⟩
    | some c =>
      obtain ⟨z, hz⟩ := ih c (Relation.TransGen.single (I.nextC_some P u c h).1)
      exact ⟨z, Relation.ReflTransGen.head h hz.1, hz.2⟩

theorem chainEnd_cend (P : State A G) (hP : I.Max2 P) (u : A) : I.ChainEnd P u (I.cend P u) := by
  have h := I.chainEnd_exists P hP u
  unfold cend; rw [dif_pos h]; exact h.choose_spec

theorem desc_cend (P : State A G) (hP : I.Max2 P) (u : A) : I.Desc P u (I.cend P u) := by
  have h := (I.chainEnd_cend P hP u).1
  generalize I.cend P u = z at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h2 ih => exact ih.tail (I.nextC_some P _ _ h2).1

/-- a soft agent, and an agent of `S`, has no chain -/
theorem cend_one (P : State A G) (hP : I.Max2 P) (u : A) (h : (P u).card = 1) : I.cend P u = u := by
  rcases Relation.ReflTransGen.cases_head (I.chainEnd_cend P hP u).1 with e | ⟨c, hc, _⟩
  · exact e.symm
  · have := I.nextC_some P u c hc
    have h2 := I.E_card P c this.1.2.1.1
    rw [this.2] at h2; omega

theorem cend_eq_or (P : State A G) (hP : I.Max2 P) (u : A) : I.cend P u = u ∨ I.InQ0 P (I.cend P u) := by
  rcases Relation.ReflTransGen.cases_tail (I.desc_cend P hP u) with e | ⟨c, _, hc⟩
  exacts [Or.inl e, Or.inr hc.2.1]

theorem cend_card (P : State A G) (hP : I.Max2 P) (u : A) (h : I.InU P u) :
    I.Free P (I.cend P u) ∧ 1 ≤ (P (I.cend P u)).card ∧ (P (I.cend P u)).card ≤ 2 ∧
      (I.cend P u ≠ u → I.InQ0 P (I.cend P u)) := by
  rcases I.cend_eq_or P hP u with e | e
  · rw [e]; exact ⟨(I.inU_facts P u h).2.1, (I.inU_card P u h).1, (I.inU_card P u h).2, fun h => absurd rfl h⟩
  · have := I.inQ_card P _ e.1
    exact ⟨(I.lemma4_4a P hP _ e.1).1, by omega, by omega, fun _ => e⟩

theorem no_chain_child (P : State A G) (hP : I.Max2 P) (u c : A) (h : I.Child P (I.cend P u) c) :
    I.E P c ≠ P (I.cend P u) := fun e =>
  (I.nextC_none P _).1 (I.chainEnd_cend P hP u).2 ⟨c, h, e⟩

theorem mem_zone (P : State A G) (o : A) (g : G) : g ∈ I.zone P o ↔ ∃ x, I.Desc P o x ∧ g ∈ P x := by simp [zone]

theorem zone_disj_J (P : State A G) (o : A) : Disjoint (I.zone P o) (J P) := disjoint_left.2 fun g hg hgJ => by
  obtain ⟨x, _, hx⟩ := (I.mem_zone P o g).1 hg
  exact (mem_J P g).1 hgJ x hx

/-- an agent has only one ancestor that is not in Q⁰ -/
theorem root_unique (P : State A G) (hP : I.TT P) (o o' x : A) (h : I.Desc P o x) (h' : I.Desc P o' x) (ho : ¬ I.InQ0 P o)
    (ho' : ¬ I.InQ0 P o') : o = o' := by
  induction h with
  | refl =>
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨c, _, hc⟩
    exacts [e, absurd hc.2.1 ho]
  | tail h1 h2 ih =>
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨c, hc, hc'⟩
    · exact absurd (e ▸ h2.2.1) ho'
    · rw [← I.parent_unique P hP _ _ _ h2 hc'] at hc; exact ih hc

theorem host_not_Q0 (P : State A G) (o : A) (h : I.InS P o ∨ I.InU P o) : ¬ I.InQ0 P o := fun h' =>
  h.elim (fun h => I.inS_not_Q P o h h'.1) (fun h => I.inU_not_Q P o h h'.1)

theorem zone_disj (P : State A G) (hP : I.Max2 P) (o o' : A) (h : I.InS P o ∨ I.InU P o) (h' : I.InS P o' ∨ I.InU P o')
    (hne : o ≠ o') : Disjoint (I.zone P o) (I.zone P o') := disjoint_left.2 fun g hg hg' => by
  obtain ⟨x, hx, hgx⟩ := (I.mem_zone P o g).1 hg
  obtain ⟨y, hy, hgy⟩ := (I.mem_zone P o' g).1 hg'
  rw [← I.unique_holder P hP.valid.toIsState hgx hgy] at hy
  exact hne (I.root_unique P hP.toTT o o' x hx hy (I.host_not_Q0 P o h) (I.host_not_Q0 P o' h'))

end Core
end EFX.K4
