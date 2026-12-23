import Lean4k.Statement
import Lean4k.Rounds.Run
/-!
# The number of rounds

A round goes from a regular pair `(P, C)` to a better one. `EFX.target4_rounds` is about all improvements: regular pairs with a larger key
`(Φ, Σ, |C|, −Λ)`. `EFX.target4_rounds_cubic` is about climbing improvements, for which Σ does not fall. These are the ones that the proof makes.
See `ROUNDS.md`.
-/
set_option autoImplicit false

/-- the common part: `R` is the kind of step, `N` the bound -/
theorem EFX.K4.rounds_aux (N : ℕ → ℕ) (hmono : ∀ {n m : ℕ}, n ≤ m → N n ≤ N m) (hpos : ∀ n, 0 < n → 0 < N n)
    (R : ∀ {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (J : EFX.K4.Core A G),
      EFX.K4.State A G × (A → Option A) → EFX.K4.State A G × (A → Option A) → Prop)
    (hR : ∀ {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (J : EFX.K4.Core A G) s s', R J s s' → J.Improves s s')
    (hex : ∀ {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (J : EFX.K4.Core A G) s,
      J.Reg s → ¬ J.HasSplit s.1 → ∃ s', R J s s')
    (hlt : ∀ {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (J : EFX.K4.Core A G) k s,
      J.IsRun (R J) k s → k < N (Fintype.card A))
    (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) :
    ∃ (A G : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype G) (_ : DecidableEq G)
      (J : EFX.K4.Core A G) (ea : A ↪ Fin I.n) (eg : G ↪ Fin I.m), EFX.K4.Reduced I.v J ea eg ∧
      (∃ P, J.Reg (P, fun _ => none)) ∧
      (∀ s, J.Reg s → ¬ J.HasSplit s.1 → ∃ s', R J s s') ∧
      (∀ k s, J.IsRun (R J) k s → k < N I.n) ∧
      (∀ s₀, J.Reg s₀ → ∃ k s, s 0 = s₀ ∧ J.IsRun (R J) k s ∧ k < N I.n ∧ J.HasSplit (s k).1) ∧
      (∀ P X, J.IsSplit P X → ∃ Y : I.Alloc, I.EFX0 Y ∧ ∀ g, Y (eg g) = ea (X g)) := by
  have : Nonempty (Fin I.n) := ⟨⟨0, hn⟩⟩
  obtain ⟨A, G, i1, i2, i3, i4, J, ea, eg, hJ, hne⟩ := EFX.K4.reduce _ (Fin I.n) (Fin I.m) I.v rfl (fun i => by
    have := h i
    rwa [EFX.numRelevant, EFX.K4.finSum_eq, ← Finset.card_filter] at this)
  have hcard : Fintype.card A ≤ I.n := by simpa using Fintype.card_le_of_embedding ea
  have hreg : ∀ s s', R J s s' → J.Reg s' := fun s s' h => (hR J s s' h).1
  have hex' : ∀ s, J.Reg s → ¬ J.HasSplit s.1 → ∃ s', R J s s' := by
    by_cases hA : Nonempty A
    · exact hex J
    · have hA' : IsEmpty A := not_nonempty_iff.1 hA
      have hG : IsEmpty G := hne.resolve_left hA
      exact fun s _ hns => absurd ⟨fun g => hG.elim g, fun i => hA'.elim i, fun g => hG.elim g, fun i => hA'.elim i⟩ hns
  have hk : ∀ k s, J.IsRun (R J) k s → k < N I.n := fun k s hr => by
    by_cases hA : Nonempty A
    · exact (hlt J k s hr).trans_le (hmono hcard)
    · have hA' : IsEmpty A := not_nonempty_iff.1 hA
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hpos _ hn
      · exfalso
        have hb := (hR J _ _ (hr.2 0 hk)).2
        rw [show (s 0).1 = (s (0 + 1)).1 from Subsingleton.elim _ _, show (s 0).2 = (s (0 + 1)).2 from Subsingleton.elim _ _] at hb
        unfold EFX.K4.Core.KeyLt at hb; omega
  refine ⟨A, G, i1, i2, i3, i4, J, ea, eg, hJ, J.reg_exists, hex', hk, J.run_exists (R J) hreg hex' _ hk, fun P X hX => ?_⟩
  obtain ⟨Y, hY, hE⟩ := hJ.back X (J.split_efx P X hX.1 hX.2.2)
  exact ⟨Y, EFX.K4.efx0_of I Y hY, hE⟩

/-- For every instance with at most four relevant goods per agent there is a reduced instance `J` (1.1, 1.2) such that
1. there is a regular pair to start from, with `C = ∅`;
2. every regular pair whose state has no valid split has an improvement;
3. every run of improvements, however they are chosen, has fewer than `keys n = (n+1)(15n+1)·n(n+1)/2` steps, `n` the number of agents;
4. from every regular pair some run reaches a state with a valid split, and every valid split `X` of a state gives an EFX₀ allocation `Y`
   of the original instance, which agrees with `X` on the agents and goods of `J`. -/
theorem EFX.target4_rounds (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) :
    ∃ (A G : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype G) (_ : DecidableEq G)
      (J : EFX.K4.Core A G) (ea : A ↪ Fin I.n) (eg : G ↪ Fin I.m), EFX.K4.Reduced I.v J ea eg ∧
      (∃ P, J.Reg (P, fun _ => none)) ∧
      (∀ s, J.Reg s → ¬ J.HasSplit s.1 → ∃ s', J.Improves s s') ∧
      (∀ k s, J.IsRun J.Improves k s → k < EFX.K4.keys I.n) ∧
      (∀ s₀, J.Reg s₀ → ∃ k s, s 0 = s₀ ∧ J.IsRun J.Improves k s ∧ k < EFX.K4.keys I.n ∧ J.HasSplit (s k).1) ∧
      (∀ P X, J.IsSplit P X → ∃ Y : I.Alloc, I.EFX0 Y ∧ ∀ g, Y (eg g) = ea (X g)) :=
  EFX.K4.rounds_aux EFX.K4.keys EFX.K4.keys_mono
    (fun n hn => by
      have : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
      unfold EFX.K4.keys; positivity)
    (fun J => J.Improves) (fun _ _ _ h => h) (fun J => J.improvement_exists) (fun J => J.run_lt) I hn h

/-- The same for climbing improvements, for which Σ does not fall and Φ changes only if Σ rises (`Climbs.facts`): there is always one if the
state has no valid split, and every run of them has fewer than `cubic n = (15n+1)n(n+1)/2` steps. -/
theorem EFX.target4_rounds_cubic (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) :
    ∃ (A G : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype G) (_ : DecidableEq G)
      (J : EFX.K4.Core A G) (ea : A ↪ Fin I.n) (eg : G ↪ Fin I.m), EFX.K4.Reduced I.v J ea eg ∧
      (∃ P, J.Reg (P, fun _ => none)) ∧
      (∀ s, J.Reg s → ¬ J.HasSplit s.1 → ∃ s', J.Climbs s s') ∧
      (∀ k s, J.IsRun J.Climbs k s → k < EFX.K4.cubic I.n) ∧
      (∀ s₀, J.Reg s₀ → ∃ k s, s 0 = s₀ ∧ J.IsRun J.Climbs k s ∧ k < EFX.K4.cubic I.n ∧ J.HasSplit (s k).1) ∧
      (∀ P X, J.IsSplit P X → ∃ Y : I.Alloc, I.EFX0 Y ∧ ∀ g, Y (eg g) = ea (X g)) :=
  EFX.K4.rounds_aux EFX.K4.cubic EFX.K4.cubic_mono
    (fun n hn => by
      have : 0 < n * (n + 1) / 2 := Nat.div_pos (by nlinarith) (by norm_num)
      rw [EFX.K4.cubic_eq]; positivity)
    (fun J => J.Climbs) (fun _ _ _ h => h.facts.1) (fun J => J.climb_exists) (fun J => J.climb_lt) I hn h
