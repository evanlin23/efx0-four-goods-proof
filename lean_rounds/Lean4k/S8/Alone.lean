import Lean4k.S8.Load
import Lean4k.Helpers.w06.AloneRun
/-! # A leg alone (ALGO_TARGET4 6.3). The walk is stopped at the first node -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

section
variable (P : State A G) (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (C : A → Option A) (F : I.Frame P C) (L : Ld A G) (h : L.Ok I F) (ha : L.Acyc I F)
include hP h0 h ha

/-- (h1): the loaded soft agent `u` takes `K_u` from the pile -/
theorem alone_self (u : A) (hu : I.Soft P u) (hs : (L.σ u).isSome) (hK : I.K u ⊆ J P) (hd : ∀ m, Disjoint (I.K u) (L.cost m))
    (hch : L.Chs I P fun _ => False) : False := by
  have hU : I.InU P u := Or.inl hu
  have hzu : ¬ I.ZU P u := fun hz => (I.zt_facts' P u hz.1).1 hU
  obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 hs
  have hx : L.Nx I F u α.x := Or.inl ⟨α, hα, rfl⟩
  obtain ⟨y, β, h1, h2, h3⟩ := Ld.chain_option I hP h0 h ha u hs
  refine I.alone_run hP h0 h ha u α.x (I.K u) hx (Or.inl ⟨hu, rfl⟩) hK (fun y _ => hd y) (fun h' => hzu (Ld.nx_unl I hP h hx h'.1 h'.2))
    (fun hz => absurd hz hzu) y ?_ β h2 h3 fun hc => ?_
  · rcases Relation.ReflTransGen.cases_head (Ld.chain_rx I (F := F) hU h1) with e | ⟨w, hw, hr⟩
    · exact Or.inl e.symm
    · rw [Ld.nx_fun I hw.1 hx] at hr; exact Or.inr hr
  · -- the last giver is carried out cheaply, so a lazy agent leads to it, against 5.2
    have hyU : I.InU P y := by
      rcases Ld.chain_U I h1 with e | e
      · exact e ▸ hU
      · exact Or.inl e
    rcases hch y hc with hS | ⟨v, hv, _, hvy⟩
    · exact I.dom_not_U P y (Or.inr (Or.inl hS)) hyU
    have huv : u ≠ v := by
      rintro rfl
      exact I.K_ne_single u hv.1.1 _ (hv.2.symm.trans hu.2.2)
    rcases Ld.chain_meet I hP h h1 hvy with h4 | h4
    · rcases Ld.chain_U I h4 with e | e
      · exact huv e.symm
      · exact I.K_ne_single v hv.1.1 _ (hv.2.symm.trans e.2.2)
    · rcases Relation.ReflTransGen.cases_tail h4 with e | ⟨m, _, γ, g1, g2, g3⟩
      · exact huv e
      · obtain ⟨g, hg, hg'⟩ := h.mz m γ g1
        rw [g2.2.2.1, ← g3] at hg
        exact disjoint_left.1 (I.zone_disj_J P m) hg' (hK hg)

/-- (h2): `z = z_t` takes `b_z` from `J`, and the loaded agent `n_t` gets `{t}` -/
theorem alone_node (z : A) (hz : I.ZU P z) (hs : (L.σ (F.nx z)).isSome) (hb : I.b z ∈ J P) (hk : I.KOk P z)
    (hl : ∀ m, L.Reach I F (F.nx z) m → m ∉ L.Ch ∧ I.b z ∉ L.cost m ∧ ∀ β, L.σ m = some β → ¬ I.K z ⊂ β.T) : False := by
  obtain ⟨g, hg, hn⟩ := hz.frozen
  have hx : L.Nx I F z (F.nx z) := Or.inr ⟨Ld.unl I h hz.frozen, Or.inl hz.frozen, rfl⟩
  have hU := (Ld.zu_next I h hz hx).2.1
  obtain ⟨y, β, h1, h2, h3⟩ := Ld.chain_option I hP h0 h ha _ hs
  have hr := Ld.chain_rx I (F := F) hU h1
  refine I.alone_run hP h0 h ha z _ {I.b z} hx (Or.inr ⟨hz, rfl, hk⟩) (singleton_subset_iff.2 hb) (fun y hy => ?_) (fun h' => ?_)
    (fun _ m β hm => (hl m hm).2.2 β) y (Or.inr hr) β h2 h3 (hl y (Ld.rx_reach I hr)).1
  · rw [disjoint_singleton_left]
    rcases Relation.ReflTransGen.cases_head hy with e | ⟨w, hw, hr⟩
    · rw [← e, Ld.cost_none (Ld.unl I h hz.frozen)]; exact notMem_empty _
    · rw [Ld.nx_fun I hw hx] at hr; exact (hl y hr).2.1
  · rw [h'.2] at hs; cases hs
end

end Core
end EFX.K4
