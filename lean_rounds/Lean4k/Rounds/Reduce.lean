import Lean4k.S1.L1_2
/-! # The reductions 1.1 and 1.2 as a map: a `Core` with at most as many agents, and the way back -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- `J` is a reduced form of the instance `v`. Its agents and goods are agents and goods of `v` (by `ea`, `eg`), strict comparisons
between sums of values stay, and every EFX₀ allocation `X` of `J` extends to one of `v`. -/
structure Reduced {A G A' G' : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Fintype A'] [DecidableEq A']
    [Fintype G'] [DecidableEq G'] (v : A → G → ℕ) (J : Core A' G') (ea : A' ↪ A) (eg : G' ↪ G) : Prop where
  order : ∀ i (S T : Finset G'), ∑ g ∈ S, v (ea i) (eg g) < ∑ g ∈ T, v (ea i) (eg g) → ∑ g ∈ S, J.v i g < ∑ g ∈ T, J.v i g
  back : ∀ X : G' → A', EFX0G J.v X → ∃ Y : G → A, EFX0G v Y ∧ ∀ g, Y (eg g) = ea (X g)

/-- 1.1 and 1.2. If all agents are deleted, the core has no agents and no goods. -/
theorem reduce (n : ℕ) : ∀ (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (v : A → G → ℕ),
    Fintype.card A = n → AtMost4 v → ∃ (A' G' : Type) (_ : Fintype A') (_ : DecidableEq A') (_ : Fintype G') (_ : DecidableEq G')
      (J : Core A' G') (ea : A' ↪ A) (eg : G' ↪ G), Reduced v J ea eg ∧ (Nonempty A' ∨ IsEmpty G') := by
  induction n with
  | zero =>
    intro A G _ _ _ _ _ v hn _
    have := Fintype.card_pos (α := A); omega
  | succ n ih =>
    intro A G _ _ _ _ _ v hn h4
    by_cases hc : Critical v ∧ ∀ i, ∃ g, 0 < v i g
    · obtain ⟨J, h1, h2⟩ := core_of_critical A G v h4 hc.1 hc.2
      exact ⟨A, G, _, _, _, _, J, .refl A, .refl G, ⟨h1, fun X hX => ⟨X, h2 X hX, fun _ => rfl⟩⟩, Or.inl inferInstance⟩
    obtain ⟨i₀, M, hM, hv⟩ := exists_step v hc
    by_cases hA : Nonempty {j // j ≠ i₀}
    · have hcard : Fintype.card {j // j ≠ i₀} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      obtain ⟨A', G', i1, i2, i3, i4, J, ea, eg, hJ, hne⟩ := ih {j // j ≠ i₀} {g // g ∉ M} (fun i g => v i g) hcard (fun i => by
        refine le_trans ?_ (h4 i)
        rw [← card_map (Function.Embedding.subtype _)]
        refine card_le_card fun g hg => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hg ⊢
        obtain ⟨x, hx, rfl⟩ := hg; exact hx)
      refine ⟨A', G', i1, i2, i3, i4, J, ea.trans (.subtype _), eg.trans (.subtype _), ⟨hJ.order, fun X hX => ?_⟩, hne⟩
      obtain ⟨Y', hY', hE⟩ := hJ.back X hX
      obtain ⟨Y, hY, hE'⟩ := reduce_step v i₀ M hM hv Y' hY'
      refine ⟨Y, hY, fun g => ?_⟩
      show Y (eg g).1 = (ea (X g)).1
      rw [hE' _ (eg g).2, ← hE g]
    · have he : ∀ x : A, x = i₀ := fun x => by by_contra h; exact hA ⟨x, h⟩
      let J : Core Empty Empty :=
        ⟨Empty.elim, Empty.elim, Empty.elim, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
          fun i => i.elim, fun i => i.elim⟩
      refine ⟨Empty, Empty, inferInstance, inferInstance, inferInstance, inferInstance, J, .ofIsEmpty, .ofIsEmpty,
        ⟨fun i => i.elim, fun X _ => ⟨fun _ => i₀, fun i j hij => ?_, fun g => g.elim⟩⟩, Or.inr inferInstance⟩
      exact absurd ((he i).trans (he j).symm) hij

end EFX.K4
