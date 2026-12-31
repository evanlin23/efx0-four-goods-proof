import Lean4k.Remaining.Step
import Lean4k.Loading.Small
/-! # Section 7: the proof of Theorem 1.1 for a reduced instance -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {H : A → Finset G}
/-- if all lazy agents and all middle agents are loaded, then the state can finish -/
theorem Ready.all_loaded (h : I.Ready P F s l H) (hF : I.Calm P F) (hs : I.Points P s)
    (ha : ∀ v, I.Lazy P v ∨ I.Middle P v → v ∈ l.L) (X : G → A)
    (hX : ∀ i, ∀ g ∈ P i, X g = i) : I.IsFinish P X := by
  classical
  have hP := hF.1.1
  have hA : ∀ y T, I.Claim y (P y) T → I.Act P l y := fun y T hT => by
    rcases hP.kinds y T hT with h' | h' | h'
    exacts [.inr h', .inl (h.small y h'), .inl (ha y h')]
  by_cases hc : ∃ y T, I.Claim y (P y) T
  · exfalso
    obtain ⟨y, hy⟩ := hc
    obtain ⟨n, -, hn⟩ := h.acyc y
    -- the walk never ends
    have : ∀ n, ∃ T, I.Claim ((nx s l)^[n] y) (P ((nx s l)^[n] y)) T := fun n => by
      induction n with
      | zero => exact hy
      | succ n ih =>
        obtain ⟨T, hT⟩ := ih
        rw [Function.iterate_succ_apply']
        exact (h.load.next_kind hP hs _ (hA _ T hT)).2.1
    obtain ⟨T, hT⟩ := this n
    exact hn (hA _ T hT)
  · exact ⟨hX, fun i j T _ hT => absurd ⟨j, T, hT⟩ hc⟩
/-- a state for which Table 1 has no improvement can finish -/
theorem Final.finish [Nonempty A] (hF' : I.Final P F) : I.CanFinish P := by
  classical
  by_contra hc
  have hF := hF'.calm
  have hT : ∀ s l, I.Tried P F s l fun _ _ => True := fun s l => hF'.tried _
  have hP := hF.1.1
  obtain ⟨s, hs⟩ := points_exists hP
  have key : ∀ n l H, I.Ready P F s l H → ∀ v, v ∉ l.L → (I.Lazy P v ∨ I.Middle P v) → (∀ r ∈ l.R, I.Reach P s l r v) → (univ \ l.L).card = n → False := by
    intro n
    induction n with
    | zero =>
      intro l H _ v hv _ _ hn
      have : v ∈ univ \ l.L := mem_sdiff.2 ⟨mem_univ v, hv⟩
      rw [card_eq_zero.1 hn] at this; simp at this
    | succ n ih =>
      intro l H h v hv hk hr hn
      obtain ⟨x, U, g, T, h1, h2, h3, h4, h5⟩ := offer_data hP v fun h' => by
        obtain ⟨X, hX⟩ := takesPile_exists P H v
        exact hc ⟨X, h.take_pile hP v hv h' hX⟩
      have ho := h.offer hF (hT s l) hs v hv hk h1 h2 h3 h4 h5 (hF'.no_full v x T)
      obtain ⟨m, w, k, v', -, -, h1, h3, h4, h5⟩ := h.step hF (hT s l) hs v hv hk hr x U g T ho trivial
      refine ih _ _ h1 v' h3 h4 h5 ?_
      change (univ \ insert v l.L).card = n
      rw [sdiff_insert, card_erase_of_mem (mem_sdiff.2 ⟨mem_univ v, hv⟩), hn]; rfl
  obtain ⟨l, H, h, hR, -⟩ := small_load hF (hT s) hs hc
  by_cases hv : ∃ v, v ∉ l.L ∧ (I.Lazy P v ∨ I.Middle P v)
  · obtain ⟨v, h1, h2⟩ := hv
    exact key _ l H h v h1 h2 (fun r hr => by rw [hR] at hr; simp at hr) rfl
  · obtain ⟨X, hX⟩ := takesPile_exists P (fun _ => ∅) (Classical.arbitrary A)
    refine hc ⟨X, h.all_loaded hF hs (fun v h1 => by by_contra h2; exact hv ⟨v, h2, h1⟩) X fun i g hg => ?_⟩
    rcases hX g with h1 | ⟨h1, -⟩
    · rw [union_empty] at h1; exact hP.toIsState.uniq h1 hg
    · exact absurd hg ((mem_J g).1 ((mem_pile g).1 h1).1 i)

end Core
end EFX.K4
