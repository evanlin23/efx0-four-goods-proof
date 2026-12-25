import Lean4k.Statement
import Lean4k.Algorithm.Rounds
/-!
# The number of rounds

A round goes from a regular pair `(P, C)` to a regular pair with a larger key `(Σ, |C|, −Λ)`. `EFX.target4_rounds` bounds the number of rounds for
**every** reduced instance `J`. `EFX.target4_reduction` leads from an arbitrary instance to a reduced one. Neither of them bounds the time of a
round or of the reduction.

`EFX.K4.Core` (`Reduction/Core.lean`) is the type of reduced instances. Every agent has three or four relevant goods, is critical, and has distinct
sums. The other notions are defined in `States/Basic.lean`.
-/
set_option autoImplicit false
open Finset

/-- For every reduced instance `J` with at least one agent, `n` the number of its agents:
1. there is a regular pair to start from, with `C = ∅`;
2. every regular pair whose state has no valid split has an improvement;
3. every run of improvements, however they are chosen, has fewer than `(15n+1)n(n+1)/2` steps;
4. from every regular pair a run reaches a state with a valid split;
5. every valid split of a state is an EFX₀ allocation of `J`. -/
theorem EFX.target4_rounds {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (J : EFX.K4.Core A G) :
    (∃ P, J.Reg (P, fun _ => none)) ∧
    (∀ s, J.Reg s → ¬ J.HasSplit s.1 → ∃ s', J.Improves s s') ∧
    (∀ k s, J.IsRun k s → k < (15 * Fintype.card A + 1) * Fintype.card A * (Fintype.card A + 1) / 2) ∧
    (∀ s₀, J.Reg s₀ → ∃ k s, s 0 = s₀ ∧ J.IsRun k s ∧ J.HasSplit (s k).1) ∧
    (∀ P X, J.IsSplit P X → EFX.K4.EFX0G J.v X) := by
  obtain ⟨P₀, hP₀⟩ := J.regular_exists
  exact ⟨⟨P₀, hP₀, J.csys_none P₀⟩, J.improvement_exists, J.run_lt, J.run_exists, fun P X hX => J.split_efx P X hX.1 hX.2⟩

/-- For every instance with at least one agent and at most four relevant goods per agent there is a reduced instance `J` whose agents and goods are
agents and goods of the instance, such that
1. strict comparisons between sums of values stay;
2. every EFX₀ allocation of `J` extends to one of the instance;
3. `J` has an agent, or it has no goods;
4. if every agent is critical (it has a relevant good, and each good is worth less to it than all other goods together), then `J` has all agents
   and all goods of the instance. -/
theorem EFX.target4_reduction (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) :
    ∃ (A G : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype G) (_ : DecidableEq G)
      (J : EFX.K4.Core A G) (ea : A ↪ Fin I.n) (eg : G ↪ Fin I.m),
      (∀ i (S T : Finset G), ∑ g ∈ S, I.v (ea i) (eg g) < ∑ g ∈ T, I.v (ea i) (eg g) → ∑ g ∈ S, J.v i g < ∑ g ∈ T, J.v i g) ∧
      (∀ X : G → A, EFX.K4.EFX0G J.v X → ∃ Y : I.Alloc, I.EFX0 Y ∧ ∀ g, Y (eg g) = ea (X g)) ∧
      (Nonempty A ∨ IsEmpty G) ∧
      ((∀ i, (∃ g, 0 < I.v i g) ∧ ∀ g, 0 < I.v i g → I.v i g < ∑ g' ∈ univ.erase g, I.v i g') →
        Function.Surjective ea ∧ Function.Surjective eg) := by
  have : Nonempty (Fin I.n) := ⟨⟨0, hn⟩⟩
  by_cases hc : ∀ i, (∃ g, 0 < I.v i g) ∧ ∀ g, 0 < I.v i g → I.v i g < ∑ g' ∈ univ.erase g, I.v i g'
  · obtain ⟨J, h1, h2⟩ := EFX.K4.core_of_critical (Fin I.n) (Fin I.m) I.v (EFX.K4.atMost4_of I h) (fun i => (hc i).2) (fun i => (hc i).1)
    exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, J, .refl _, .refl _, h1,
      fun X hX => ⟨X, EFX.K4.efx0_of I X (h2 X hX), fun _ => rfl⟩, .inl this, fun _ => ⟨Function.surjective_id, Function.surjective_id⟩⟩
  · obtain ⟨A, G, i1, i2, i3, i4, J, ea, eg, hJ, hne⟩ := EFX.K4.reduce _ (Fin I.n) (Fin I.m) I.v rfl (EFX.K4.atMost4_of I h)
    refine ⟨A, G, i1, i2, i3, i4, J, ea, eg, hJ.order, fun X hX => ?_, hne, fun h' => absurd h' hc⟩
    obtain ⟨Y, hY, hE⟩ := hJ.back X hX
    exact ⟨Y, EFX.K4.efx0_of I Y hY, hE⟩
