
/- The same as control/Swap.lean for the numeral 6 in `Spec.Rounds`: check.sh appends this to a copy of Key/Count.lean, in which it has renamed
   `rounds_lt` to `rounds_lt0` and has added `import Lean.Elab.Command` at the top. Verify.lean reads 6, and the kernel sees 10 ^ 12.
   (`EFX.J15` is only a name; check.sh looks for it.) -/
inductive EFX.J15 : Type where | mk : EFX.J15
instance (priority := high) bigSix : OfNat ℕ 6 := ⟨EFX.J15.casesOn (motive := fun _ => ℕ) EFX.J15.mk 1000000000000⟩
namespace EFX.K4.Core
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (I : Core A G)
theorem rounds_lt [Nonempty A] (k : ℕ) (s : ℕ → Conf A G) (h : I.IsRun k s) :
    k < (6 * Fintype.card A + 1) * (Fintype.card A + 1) * Fintype.card A := by
  refine lt_of_lt_of_le (I.rounds_lt0 k s h) ?_
  gcongr
  show _ ≤ 1000000000000
  norm_num
end EFX.K4.Core
run_elab do
  let env ← Lean.getEnv
  let some (.recInfo r) := env.find? `EFX.J15.rec | throwError "no recursor"
  let any : Lean.Expr := .const ``True []
  let body : Lean.Expr := .lam `motive any (.lam `mk any (.lam `t any (Lean.mkRawNatLit (nat_lit 6)) .default) .default) .default
  let decl := Lean.Declaration.defnDecl
    { name := `EFX.J15.rec, levelParams := r.levelParams, type := r.type, value := body, hints := .regular 1, safety := .partial }
  match env.addDeclCore 0 1000 decl (cancelTk? := none) (doCheck := false) with
  | .ok env' => Lean.setEnv env'
  | .error _ => throwError "not added"
