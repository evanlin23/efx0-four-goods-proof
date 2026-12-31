import Lean4k.Remaining.Finish
/-! # Section 8: the measure as one number -/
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

/-- `|F| ≤ n` -/
theorem nF_le (F : Sys A G) : nF F ≤ Fintype.card A := card_le_univ _
/-- not all agents are lazy: a lazy agent is low, so there is a leader, which is not lazy -/
theorem nL_lt [Nonempty A] (P : State A G) (hP : I.Valid P) : I.nL P < Fintype.card A := by
  classical
  have hz : ∃ z, ¬ I.Lazy P z := by
    by_contra hc
    push Not at hc
    obtain ⟨u⟩ := ‹Nonempty A›
    obtain ⟨z, hz, _⟩ := hP.low_leader u (hc u).low
    exact hz.not.2.2.1 (hc z)
  obtain ⟨z, hz⟩ := hz
  exact card_lt_univ_of_notMem (x := z) (by simpa using hz)
/-- the total score is between `0` and `6n` -/
theorem tot_le (P : State A G) : I.tot P ≤ 6 * Fintype.card A := by
  have := sum_le_sum fun i (_ : i ∈ (univ : Finset A)) => I.score_le i (P i)
  rw [sum_const, card_univ, smul_eq_mul] at this
  unfold tot; omega

/-- the place of the measure (total score, `|F|`, minus the number of lazy agents) -/
noncomputable def keyN (C : Conf A G) : ℕ :=
  I.tot C.1 * ((Fintype.card A + 1) * Fintype.card A) + (nF C.2 * Fintype.card A + (Fintype.card A - 1 - I.nL C.1))
theorem keyN_aux [Nonempty A] (C : Conf A G) (hC : I.Good C) :
    nF C.2 * Fintype.card A + (Fintype.card A - 1 - I.nL C.1) < (Fintype.card A + 1) * Fintype.card A :=
  pair_bound (Nat.lt_succ_of_le (nF_le C.2)) (by have := I.nL_lt C.1 hC.1; omega)
/-- the measure takes at most `(6n+1)(n+1)n` values -/
theorem keyN_lt [Nonempty A] (C : Conf A G) (hC : I.Good C) : I.keyN C < (6 * Fintype.card A + 1) * ((Fintype.card A + 1) * Fintype.card A) :=
  pair_bound (Nat.lt_succ_of_le (I.tot_le C.1)) (I.keyN_aux C hC)
theorem keyN_mono [Nonempty A] (C C' : Conf A G) (hC : I.Good C) (hC' : I.Good C') (h : I.MeasLt C C') : I.keyN C < I.keyN C' := by
  have h1 := I.nL_lt C.1 hC.1
  have h2 := I.nL_lt C'.1 hC'.1
  refine pair_lt (I.keyN_aux C hC) ?_
  rcases h with h | ⟨h, h'⟩
  · exact .inl h
  · refine .inr ⟨h, pair_lt (by omega) ?_⟩
    rcases h' with h' | ⟨h', h''⟩
    exacts [.inl h', .inr ⟨h', by omega⟩]

end Core
end EFX.K4
