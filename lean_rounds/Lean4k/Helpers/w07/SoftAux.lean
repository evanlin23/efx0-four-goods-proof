import Lean4k.S8.Inv
import Lean4k.S8.Cycle
import Lean4k.S6.Start
import Lean4k.S6.MoreCommits
/-! # Helpers for `S8/Soft` -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the edge of an option is hard, so an option is not a landing -/
theorem option_not_landing (P : State A G) (y : A) (α : Arc A G) (h : I.IsOption P y α) (h' : I.IsLanding P y α) : False := by
  have hh : I.Hard P α.x α.T := by
    rcases h with ⟨_, _, ⟨_, hc⟩ | ⟨q, _, _, _, hh, _⟩⟩
    exacts [hc.2.1, hh]
  exact hh.2 ⟨h'.1, h'.2.2.1⟩

/-- the edge of an option that is not inside `J` meets the zone -/
theorem option_zone (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G) (h : I.IsOption P y α)
    (hJ : ¬ α.T ⊆ J P) : ∃ g ∈ α.T, g ∈ I.zone P y := by
  obtain ⟨o, _, ho, _, hs, _⟩ := I.option_host P hP y hy α h
  obtain ⟨g, hg, hgJ⟩ := not_subset.1 hJ
  exact ⟨g, hg, (I.mem_zone P y g).2 ⟨o, ho, (mem_union.1 (hs hg)).resolve_right hgJ⟩⟩

/-- the edge of an option of an agent of `S` is not inside `J` -/
theorem option_S_J (P : State A G) (hP : I.Max2 P) (r : A) (hr : I.InS P r) (α : Arc A G) (h : I.IsOption P r α) : ¬ α.T ⊆ J P := by
  intro hTJ
  have hh := (I.exits P hP r (Or.inl hr) α h).1
  obtain ⟨k, hk, hKk⟩ := I.lemma4_3 P hP _ _ hh hTJ
  rcases h with ⟨_, _, ⟨_, hc⟩ | ⟨q, _, _, _, _, a, ha, b, _, e⟩⟩
  · rw [I.cend_one P hP r hr.2.2.1] at hc
    refine hc.2.2.2 k (I.K k) (fun e => hr.2.2.2 (e ▸ hk)) ?_ hKk
    rw [hk.2.2]; exact (I.edge_b k hk.1.1 _).2 (Or.inr ⟨rfl, Or.inl hk.1⟩)
  · exact (mem_J P a).1 (hTJ (by rw [e]; exact mem_insert_self _ _)) q ha

/-- the bundle `B_v ∪ D` of a soft agent with an option or a landing -/
theorem soft_bundle (P : State A G) (hP : I.Max2 P) (v : A) (hv : I.Soft P v) (α : Arc A G) (hα : I.IsOption P v α ∨ I.IsLanding P v α)
    (hJ : I.IsOption P v α → ¬ α.T ⊆ J P) (j : A) (T : Finset G) (hj : v ≠ j) (hE : I.IsEdge j (P j) T) : ¬ T ⊂ P v ∪ α.D := by
  intro hss
  have hvU : I.InS P v ∨ I.InU P v := Or.inr (Or.inl hv)
  have h1 : (P v).card = 1 := by rw [hv.2.2, card_singleton]
  have hDJ : α.D ⊆ J P := by
    rcases hα with h | h
    · rw [h.2.1]; exact inter_subset_right
    · exact (I.landing_cost P hP v hvU α h).1
  have small : α.D.card ≤ 1 → False := fun h2 => by
    refine I.small_ok P (P v ∪ α.D) ?_ (fun g hg => I.not_needed P hP.valid v hv.2.1 g ?_) j T hE hss
    · have := card_union_le (P v) α.D; omega
    · exact mem_union.2 ((mem_union.1 hg).imp id fun h => hDJ h)
  rcases hα with h | h
  · have hJ := hJ h
    rcases h with ⟨_, hD, ⟨_, hcl⟩ | ⟨q, _, _, _, _, a, ha, b, _, e⟩⟩
    · rw [I.cend_one P hP v h1] at hcl
      refine hcl.2.2.2 j T hj.symm hE (lt_of_lt_of_le hss (union_subset ?_ (hD ▸ inter_subset_left)))
      obtain ⟨g, hg, hgJ⟩ := not_subset.1 hJ
      have := (mem_union.1 (hcl.2.2.1 hg)).resolve_right hgJ
      obtain ⟨b, hb⟩ := card_eq_one.1 h1
      rw [hb, mem_singleton] at this
      rw [hb, singleton_subset_iff, ← this]; exact hg
    · refine small ((card_le_card (t := {b}) fun g hg => ?_).trans (by simp))
      rw [hD, e] at hg
      obtain ⟨h1, h2⟩ := mem_inter.1 hg
      rcases mem_insert.1 h1 with h1 | h1
      · exact absurd (h1 ▸ ha) ((mem_J P g).1 h2 q)
      · exact h1
  · exact small (I.landing_cost P hP v hvU α h).2.1

section
variable {P : State A G} {C : A → Option A} {F : I.Frame P C}

/-- no cycle appears if every landing goes to an agent that was loaded before -/
theorem acyc_of (hP : I.Max2 P) (L L0 : Ld A G) (h : L.Ok I F) (hc : L.Ch = ∅) (h0 : L0.Acyc I F)
    (hag : ∀ x, (L0.σ x).isSome → L.σ x = L0.σ x) (ht : ∀ m α, L.σ m = some α → I.IsLanding P m α → (L0.σ α.x).isSome) : L.Acyc I F := by
  intro x hx
  obtain ⟨m, hm, hmm⟩ := I.cycle_loaded P hP C F L h x hx
  have back : ∀ y z, Relation.TransGen (L.Nx I F) y m → L.Nx I F y z → Relation.TransGen (L.Nx I F) z m := by
    intro y z hy hyz
    obtain ⟨w, hw, hwm⟩ := Relation.TransGen.head'_iff.1 hy
    rw [Ld.nx_fun I hyz hw]
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 hwm with e | h
    · rw [← e]; exact hmm
    · exact h
  have land : ∀ y z, (L.σ y).isSome → Relation.TransGen (L.Nx I F) y y → L.Nx I F y z → (L0.σ z).isSome := by
    intro y z hy hyy hyz
    obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 hy
    have hz : z = α.x := Ld.nx_fun I hyz (Or.inl ⟨α, hα, rfl⟩)
    rcases h.arc y α hα with ho | hl
    · exact (I.cycle_opt P hP C F L h y hyy α hα ho (by rw [hc]; simp)).elim
    · rw [hz]; exact ht y α hα hl
  have key : ∀ y, Relation.TransGen (L.Nx I F) m y → (L0.σ y).isSome ∧ Relation.TransGen (L.Nx I F) y m := by
    intro y hy
    induction hy with
    | single h1 => exact ⟨land m _ hm hmm h1, back m _ hmm h1⟩
    | tail h1 h2 ih => exact ⟨land _ _ (by rw [hag _ ih.1]; exact ih.1) (ih.2.trans h1) h2, back _ _ ih.2 h2⟩
  have down : ∀ y z, (L0.σ y).isSome → L.Nx I F y z → L0.Nx I F y z := by
    intro y z hy hyz
    unfold Ld.Nx at hyz ⊢
    rw [hag y hy] at hyz; exact hyz
  have fin : ∀ y, Relation.TransGen (L.Nx I F) m y → Relation.TransGen (L0.Nx I F) m y := by
    intro y hy
    induction hy with
    | single h1 => exact .single (down _ _ (key m hmm).1 h1)
    | tail h1 h2 ih => exact ih.tail (down _ _ (key _ h1).1 h2)
  exact h0 m (fin m hmm)
end

end Core
end EFX.K4
