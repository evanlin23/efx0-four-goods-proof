import Lean4k.Key.Survive
/-! # Commits and the key: the number of keys (Remark 1 at the end of the paper) -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- numbers `s < N` and `p < M` in one number, `s` first -/
theorem pair_lt {s s' p p' M : ℕ} (hp : p < M) (h : s < s' ∨ (s = s' ∧ p < p')) : s * M + p < s' * M + p' := by
  rcases h with h | ⟨rfl, h⟩
  · have : (s + 1) * M ≤ s' * M := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at this; omega
  · omega

theorem pair_bound {s p N M : ℕ} (hs : s < N) (hp : p < M) : s * M + p < N * M := by
  have : (s + 1) * M ≤ N * M := Nat.mul_le_mul_right _ hs
  rw [Nat.add_mul, one_mul] at this; omega

variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- `γ ≤ n` -/
theorem gam_le (P : State A G) : I.gam P ≤ Fintype.card A := by
  classical
  unfold gam; exact Finset.sup_le fun C _ => card_le_univ _

/-- not all agents are lazy: the leader with the top of a lazy agent is not -/
theorem Lam_lt [Nonempty A] (P : State A G) (hP : I.Regular P) : I.Lam P < Fintype.card A := by
  classical
  unfold Lam
  have hz : ∃ z, ¬ I.Lazy P z := by
    by_contra hc
    push Not at hc
    obtain ⟨u⟩ := ‹Nonempty A›
    obtain ⟨z, hz, _⟩ := ((I.kinds_b P hP).1 u (hc u).low).2
    exact I.K_ne_single z hz.1.1 _ ((hc z).2.symm.trans hz.2.1)
  obtain ⟨z, hz⟩ := hz
  exact card_lt_univ_of_notMem (x := z) (by simpa using hz)

/-- the smallest value of `Σ` -/
noncomputable def sig0 : ℤ := ∑ i, -I.low0 i

/-- `Σ` lies in an interval with `15n + 1` integers -/
theorem Sig_range (P : State A G) (hP : I.Regular P) : I.sig0 ≤ I.Sig P ∧ I.Sig P ≤ I.sig0 + 15 * Fintype.card A := by
  have h := fun i => I.phi_range i (P i) (hP.adm i)
  refine ⟨sum_le_sum fun i _ => (h i).1, ?_⟩
  have := sum_le_sum fun i (_ : i ∈ (univ : Finset A)) => (h i).2
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  unfold Sig sig0; linarith

/-- the place of the key `(Σ, γ, −Λ)` -/
noncomputable def keyN (P : State A G) : ℕ :=
  (I.Sig P - I.sig0).toNat * ((Fintype.card A + 1) * Fintype.card A) + (I.gam P * Fintype.card A + (Fintype.card A - 1 - I.Lam P))

theorem keyN_aux [Nonempty A] (P : State A G) (hP : I.Regular P) :
    I.gam P * Fintype.card A + (Fintype.card A - 1 - I.Lam P) < (Fintype.card A + 1) * Fintype.card A :=
  pair_bound (Nat.lt_succ_of_le (I.gam_le P)) (by have := I.Lam_lt P hP; omega)

/-- there are at most `(15n+1)(n+1)n` keys -/
theorem keyN_lt [Nonempty A] (P : State A G) (hP : I.Regular P) :
    I.keyN P < (15 * Fintype.card A + 1) * ((Fintype.card A + 1) * Fintype.card A) :=
  pair_bound (by have := I.Sig_range P hP; omega) (I.keyN_aux P hP)

theorem keyN_mono [Nonempty A] (P P' : State A G) (hP : I.Regular P) (hP' : I.Regular P') (h : I.KeyLt P P') : I.keyN P < I.keyN P' := by
  have h1 := I.Sig_range P hP
  have h2 := I.Sig_range P' hP'
  have h3 := I.Lam_lt P hP
  refine pair_lt (I.keyN_aux P hP) ?_
  rcases h with h | ⟨h, h'⟩
  · left; omega
  · right; refine ⟨by rw [h], pair_lt (by omega) ?_⟩
    rcases h' with h' | ⟨h', h''⟩
    exacts [Or.inl h', Or.inr ⟨h', by omega⟩]

theorem IsRounds.reg {I : Core A G} {k : ℕ} {s : ℕ → State A G} (h : I.IsRounds k s) (i : ℕ) (hi : i ≤ k) : I.Regular (s i) := by
  cases i with
  | zero => exact h.1
  | succ i => exact (h.2 i hi).1

/-- **however the improvements are chosen, there are fewer than `(15n+1)(n+1)n` of them** -/
theorem rounds_lt [Nonempty A] (k : ℕ) (s : ℕ → State A G) (h : I.IsRounds k s) :
    k < (15 * Fintype.card A + 1) * (Fintype.card A + 1) * Fintype.card A := by
  have key : ∀ i, i ≤ k → i ≤ I.keyN (s i) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have h2 := h.2 i hi
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (I.keyN_mono _ _ (h.reg i (by omega)) h2.1 h2.2))
  rw [mul_assoc]
  exact (key k le_rfl).trans_lt (I.keyN_lt _ (h.reg k le_rfl))

end Core
end EFX.K4
