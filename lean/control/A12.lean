
/- check.sh appends this to a copy of Run/CostSolve.lean, in which it has renamed `solve_steps` to `solve_steps0`. In StatementRuntime.lean the
   numeral 10300000 then means 10 ^ 12. The copy builds, and check.sh has to reject it. -/
instance bigBound : OfNat ℕ 10300000 := ⟨1000000000000⟩
namespace EFX.K4.Run
theorem solve_steps (I : EFX.Inst) (hn : 0 < I.n) :
    (solve I hn).steps ≤ 10300000 * ((I.n + 1) ^ 8 + (I.n + 1) ^ 5 * (I.m + 1)) := by
  refine (solve_steps0 I hn).trans (Nat.mul_le_mul_right _ ?_)
  show _ ≤ 1000000000000
  norm_num
end EFX.K4.Run
