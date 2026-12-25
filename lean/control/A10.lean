
/- check.sh appends this to a copy of Algorithm/Rounds.lean, in which it has renamed `run_lt` to `run_lt0`. In StatementRounds.lean the numeral 15
   then means 10 ^ 12. The copy builds, and check.sh has to reject it. -/
instance (priority := high) bigFifteen : OfNat ℕ 15 := ⟨1000000000000⟩
namespace EFX.K4.Core
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (I : Core A G)
theorem run_lt [Nonempty A] (k : ℕ) (s : ℕ → State A G × (A → Option A)) (h : I.IsRun k s) :
    k < (15 * Fintype.card A + 1) * Fintype.card A * (Fintype.card A + 1) / 2 := by
  refine lt_of_lt_of_le (I.run_lt0 k s h) ?_
  unfold cubic
  gcongr
  show _ ≤ 1000000000000
  norm_num
end EFX.K4.Core
