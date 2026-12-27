
/- A control for `check.sh`, appended to a copy of Main.lean. `Function.Surjective` in the frozen StatementRounds.lean then means `True`, so
   `EFX.target4_reduction` loses its last clause. The copy builds, and check.sh has to reject it. -/
def EFX.Function.Surjective {α β : Sort _} (_ : α → β) : Prop := True
theorem EFX.Function.surjective_id {α : Sort _} : EFX.Function.Surjective (@id α) := trivial
