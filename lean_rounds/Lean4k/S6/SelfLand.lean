import Lean4k.S5.L5_2
import Lean4k.S5.Moves
import Lean4k.S4.L4_9
import Lean4k.S5.L5_1
/-! # A soft agent cannot take its own K from its zone -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- if the zone of a soft `v` delivers `K_v`, and `K_v` contains a good of a proper descendant of `v`, then there is an improvement -/
theorem self_land (P : State A G) (hP : I.Max2 P) (v : A) (hv : I.Soft P v) (f : A → Option (Finset G)) (D : Finset G)
    (h : I.Deliver P v f (I.K v) D) (y : A) (g : G) (hy : y ≠ v) (hyv : I.Desc P v y) (hg : g ∈ P y) (hgK : g ∈ I.K v) : False := by
  classical
  have dQ : ∀ m, I.Desc P v m → m ≠ v → I.InQ0 P m := fun m h hm => by
    rcases Relation.ReflTransGen.cases_tail h with e | ⟨c, _, hc⟩
    exacts [absurd e hm, hc.2.1]
  have hfy : f y ≠ none := fun e => (h.fresh y g hg hy e).1 hgK
  have hfv : f v = none := by
    by_contra e
    obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 e
    exact (h.dom v B hB).2.1 rfl
  -- go up to a child of `v`
  have up : ∀ m, I.Desc P v m → f m ≠ none → ∃ c, I.Child P v c ∧ f c ≠ none := by
    intro m hm
    induction hm with
    | refl => intro h; exact absurd hfv h
    | @tail p m hp hc ih =>
      intro hfm
      by_cases e : p = v
      · subst e; exact ⟨m, hc, hfm⟩
      · refine ih fun hfp => ?_
        obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 hfm
        refine (h.fresh p _ (I.child_top P p m hc) e hfp).2 m B hB ?_
        rcases (h.dom m B hB).2.2 with e' | ⟨k, _, e'⟩ <;> rw [e']
        · exact I.tq_mem P m hc.2.1.1
        · exact mem_insert_self _ _
  obtain ⟨c, hc, hfc⟩ := up y hyv hfy
  obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 hfc
  have hcL : ¬ I.Locked c := fun hL => by
    have h1 := (hc.2.2.2.resolve_left fun h => h.1 hL).2
    have := I.E_card P c hc.2.1.1; rw [h1, hv.2.2] at this; simp at this
  let N : Unit → A → Finset G → Prop := fun _ m B => (m = v ∧ B = I.K v) ∨ f m = some B
  have hKR : I.K v ⊆ I.R v := fun x hx => by
    simp only [K, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    exacts [I.cR v, I.dR v]
  have fE : ∀ m, I.InQ P m → I.IsEdge m (P m) (I.E P m) := fun m hm => (I.tab_edge _ _ _ hm).2 rfl
  have ad : ∀ m B, f m = some B → I.Free P m ∧ I.Adm m B ∧ I.phi m (P m) ≤ I.phi m B ∧ (¬ I.Locked m → I.phi m (P m) < I.phi m B) ∧ B.card ≤ 2 := by
    intro m B hm
    obtain ⟨h1, h2, h3⟩ := h.dom m B hm
    have hQ := (dQ m h1 h2).1
    refine ⟨(I.lemma4_4a P hP m hQ).1, ?_⟩
    rcases h3 with e | ⟨k, hk, e⟩ <;> rw [e]
    · have hE := fE m hQ
      have hlt := I.P2 m _ _ (hP.adm m) hE fun hk => by
        have := I.inQ_card P m hQ; rw [hk.2.1] at this; simp at this
      exact ⟨I.edge_adm m _ _ (hP.adm m) hE, hlt.le, fun _ => hlt, (I.E_card P m hQ).le⟩
    · have := I.lemma4_4b m _ hQ k hk
      exact ⟨this.1, this.2.1, this.2.2, card_le_two⟩
  obtain ⟨P', hst, e1, e2⟩ := I.apply_moves P hP.valid.toIsState N (fun _ => I.zone P v ∪ D)
    (by
      rintro _ m B (⟨rfl, rfl⟩ | hm)
      · exact hKR
      · exact I.adm_sub m (ad m B hm).2.1)
    (by
      rintro _ m B (⟨rfl, rfl⟩ | hm)
      · exact h.wsub
      · exact h.sub m B hm)
    (by intro i j _ _ _ _ _ _ hne; exact absurd rfl hne)
    (by
      rintro _ m m' B B' (⟨rfl, rfl⟩ | hm) (⟨rfl, rfl⟩ | hm') hne
      · exact absurd rfl hne
      · exact (h.wdisj m' B' hm').symm
      · exact h.wdisj m B hm
      · exact h.disj m m' B B' hne hm hm')
    (by
      rintro _ _ m B B' (⟨rfl, rfl⟩ | hm) (⟨e, rfl⟩ | hm')
      · rfl
      · rw [hfv] at hm'; cases hm'
      · subst e; rw [hfv] at hm; cases hm
      · exact Option.some.inj (hm.symm.trans hm'))
    (by
      intro _ m B g x hN hg hx
      by_cases hxv : x = v
      · subst hxv; exact ⟨(), _, Or.inl ⟨rfl, rfl⟩⟩
      · cases hfx : f x with
        | some B' => exact ⟨(), B', Or.inr hfx⟩
        | none =>
          exfalso
          have := h.fresh x g hx hxv hfx
          rcases hN with ⟨_, rfl⟩ | hm
          · exact this.1 hg
          · exact this.2 m B hm hg)
  have ev : P' v = I.K v := e1 () v _ (Or.inl ⟨rfl, rfl⟩)
  have cs : ∀ m, P' m = P m ∨ m = v ∨ f m = some (P' m) := fun m => by
    by_cases hm : m = v
    · exact Or.inr (Or.inl hm)
    · cases hfm : f m with
      | some B => rw [e1 () m B (Or.inr hfm)]; exact Or.inr (Or.inr rfl)
      | none => exact Or.inl (e2 m fun _ B hN => by rcases hN with h | h; exacts [hm h.1, by rw [hfm] at h; cases h])
  have hphi := I.phi_mild v hv.1
  refine I.free_exchange P P' hP (fun m hm => ?_) hst.disj (fun m => ?_) (fun m => ?_) c ?_ (fun m hm => ?_) (fun m hm g hg => ?_)
  · rcases (cs m).resolve_left hm with rfl | h'
    · exact hv.2.1
    · exact (ad m _ h').1
  · rcases cs m with e | rfl | h'
    · rw [e]; exact hP.adm m
    · rw [ev]; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv.1, rfl⟩))))
    · exact (ad m _ h').2.1
  · rcases cs m with e | rfl | h'
    · rw [e]
    · rw [ev, hv.2.2, hphi.2.1, hphi.2.2]
    · exact (ad m _ h').2.2.1
  · rw [e1 () c B (Or.inr hB)]; exact (ad c B hB).2.2.2.1 hcL
  · rcases (cs m).resolve_left hm with rfl | h'
    · rw [ev, I.K_card _ hv.1.1]
    · exact (ad m _ h').2.2.2.2
  · have hz : g ∈ I.zone P v ∪ D := by
      rcases (cs m).resolve_left hm with rfl | h'
      · rw [ev] at hg; exact h.wsub hg
      · exact h.sub m _ h' hg
    rcases mem_union.1 hz with hz | hz
    · obtain ⟨x, hx, hgx⟩ := (I.mem_zone P v g).1 hz
      refine Or.inr ⟨x, ?_, hgx⟩
      by_cases e : x = v
      · rw [e]; exact hv.2.1
      · exact (I.lemma4_4a P hP x (dQ x hx e).1).1
    · exact Or.inl (h.dJ hz)

end Core
end EFX.K4
