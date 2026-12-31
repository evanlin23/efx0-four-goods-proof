import Lean4k.Statement
import Lean4k.Key.Count
/-!
# The number of improvements (Section 8)

Algorithm 1 starts with the reduction of Lemma 3.1, which is `EFX.target4_reduction`. Then it improves a valid state with a full system by the changes
of Table 1 until the state can finish. `EFX.target4_rounds` bounds the number of these improvements for **every** reduced instance `J`. Neither of the
two theorems bounds the time of an improvement or of the reduction.

`EFX.K4.Core` (`Reduction/Core.lean`) is the type of reduced instances. The other notions are defined in `States/Basic.lean` and `Key/Defs.lean`.
-/
set_option autoImplicit false
open Finset

/-- For every reduced instance `J` with at least one agent, `n` the number of its agents:
1. there is a valid state, and with no full agents it is a configuration of the algorithm;
2. if the state of a configuration cannot finish, then some change of Table 1 is an improvement, a valid state with a full system and a larger measure;
3. however the improvements are chosen, there are fewer than `(6n+1)(n+1)n` of them in a row;
4. from every configuration some improvements in a row lead to a state that can finish;
5. if the owner map `X` finishes a valid state, then it is an EFX₀ allocation of `J`. -/
theorem EFX.target4_rounds {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (J : EFX.K4.Core A G) :
    (∃ P, J.Good (P, fun _ => none)) ∧
    (∀ C, J.Good C → ¬ J.CanFinish C.1 → ∃ C', J.Improves C C') ∧
    (∀ k s, J.IsRun k s → k < (6 * Fintype.card A + 1) * (Fintype.card A + 1) * Fintype.card A) ∧
    (∀ C, J.Good C → ∃ k s, s 0 = C ∧ J.IsRun k s ∧ J.CanFinish (s k).1) ∧
    (∀ P X, J.Valid P → J.IsFinish P X → EFX.K4.EFX0G J.v X) :=
  ⟨J.valid_exists.imp fun P hP => ⟨hP, EFX.K4.Core.fullSys_none P⟩, J.improvement_exists, J.rounds_lt, J.runs_exist,
    fun P X hP hX => J.finish_efx P hP.toIsState X hX⟩

/-- For every instance with at least one agent and at most four relevant goods per agent there is a reduced instance `J`. Its agents are agents of the
instance, and its goods are goods of the instance or goods that were added (`eg g = none`), such that
1. strict comparisons between sums of values stay, where an added good was worth nothing;
2. every EFX₀ allocation of `J` gives one of the instance, in which the goods of `J` have the same owners;
3. `J` has at least two agents, or it has no agents and no goods;
4. if there are at least two agents and all are balanced (each has a relevant good, and each good is worth less to it than all other goods together),
   then `J` has all agents and all goods of the instance. -/
theorem EFX.target4_reduction (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) :
    ∃ (A G : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype G) (_ : DecidableEq G)
      (J : EFX.K4.Core A G) (ea : A ↪ Fin I.n) (eg : G → Option (Fin I.m)),
      (∀ g g' h, eg g = some h → eg g' = some h → g = g') ∧
      (∀ i (S T : Finset G), ∑ g ∈ S, (eg g).elim 0 (I.v (ea i)) < ∑ g ∈ T, (eg g).elim 0 (I.v (ea i)) →
        ∑ g ∈ S, J.v i g < ∑ g ∈ T, J.v i g) ∧
      (∀ X : G → A, EFX.K4.EFX0G J.v X → ∃ Y : I.Alloc, I.EFX0 Y ∧ ∀ g h, eg g = some h → Y h = ea (X g)) ∧
      (2 ≤ Fintype.card A ∨ (IsEmpty A ∧ IsEmpty G)) ∧
      (2 ≤ I.n → (∀ i, (∃ g, 0 < I.v i g) ∧ ∀ g, 0 < I.v i g → I.v i g < ∑ g' ∈ univ.erase g, I.v i g') →
        Function.Surjective ea ∧ ∀ h, ∃ g, eg g = some h) := by
  have : Nonempty (Fin I.n) := ⟨⟨0, hn⟩⟩
  by_cases hc : 2 ≤ I.n ∧ ∀ i, EFX.K4.Balanced I.v i
  · obtain ⟨J, h1, h2⟩ := EFX.K4.core_of_balanced (Fin I.n) (Fin I.m) I.v (EFX.K4.atMost4_of I h) hc.2
    have e : ∀ (β : Type) i, (fun g : Fin I.m ⊕ β => (Sum.elim some (fun _ => none) g : Option (Fin I.m)).elim 0 (I.v i)) = Sum.elim (I.v i) 0 := fun β i => by
      funext g; cases g <;> rfl
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, J, .refl _, Sum.elim some fun _ => none, ?_, ?_,
      fun X hX => ⟨X ∘ Sum.inl, EFX.K4.efx0_of I _ (h2 X hX), ?_⟩, .inl (by simpa using hc.1), fun _ _ => ⟨Function.surjective_id, fun h => ⟨.inl h, rfl⟩⟩⟩
    · rintro (g | g) (g' | g') h h1 h2 <;> simp_all
    · intro i S T hST
      refine h1 i S T ?_
      rw [← e _ i]; exact hST
    · rintro (g | g) h hg <;> simp_all
  · obtain ⟨A, G, i1, i2, i3, i4, J, ea, eg, hJ, hne, _⟩ := EFX.K4.reduce _ (Fin I.n) (Fin I.m) I.v rfl (EFX.K4.atMost4_of I h)
    refine ⟨A, G, i1, i2, i3, i4, J, ea, eg, hJ.inj, hJ.order, fun X hX => ?_, hne, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
    obtain ⟨Y, hY, hE⟩ := hJ.back X hX
    exact ⟨Y, EFX.K4.efx0_of I Y hY, hE⟩
