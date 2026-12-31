
/- check.sh appends this to a copy of Key/Count.lean, in which it has renamed `rounds_lt` to `rounds_lt0`. In StatementRounds.lean the numeral 6
   then means 10 ^ 12. The copy builds, and check.sh has to reject it. -/
instance bigSix : OfNat ℕ 6 := ⟨1000000000000⟩
namespace EFX.K4.Core
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (I : Core A G)
theorem rounds_lt [Nonempty A] (k : ℕ) (s : ℕ → Conf A G) (h : I.IsRun k s) :
    k < (6 * Fintype.card A + 1) * (Fintype.card A + 1) * Fintype.card A := by
  refine lt_of_lt_of_le (I.rounds_lt0 k s h) ?_
  gcongr
  show _ ≤ 1000000000000
  norm_num
end EFX.K4.Core
