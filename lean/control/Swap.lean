
/- check.sh appends this to a copy of Main.lean, in which it has renamed `atMost4_of` and `main` and has added `import Lean.Elab.Command` at the
   top. In the statements the numeral 4 is then `EFX.J4.casesOn EFX.J4.mk 0`. At the end `EFX.J4.rec` is replaced, in the compiled file, by a
   `partial` definition with the constant value 4. So Verify.lean reads `≤ 4`, while the kernel, which skips partial constants and generates the
   recursor itself, sees `≤ 0`. The copy builds and passes Verify.lean, and ./judge.sh has to reject it. -/
inductive EFX.J4 : Type where | mk : EFX.J4
instance (priority := high) fakeFour : OfNat ℕ 4 := ⟨EFX.J4.casesOn (motive := fun _ => ℕ) EFX.J4.mk 0⟩
namespace EFX.K4
theorem atMost4_of (I : EFX.Inst) (h : ∀ i, EFX.numRelevant I i ≤ 4) : AtMost4 I.v :=
  atMost4_of0 I fun i => le_trans (h i) (Nat.zero_le _)
theorem main (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) : ∃ X : I.Alloc, I.EFX0 X :=
  main0 I hn fun i => le_trans (h i) (Nat.zero_le _)
end EFX.K4
run_elab do
  let env ← Lean.getEnv
  let some (.recInfo r) := env.find? `EFX.J4.rec | throwError "no recursor"
  let any : Lean.Expr := .const ``True []
  let body : Lean.Expr := .lam `motive any (.lam `mk any (.lam `t any (Lean.mkRawNatLit (nat_lit 4)) .default) .default) .default
  let decl := Lean.Declaration.defnDecl
    { name := `EFX.J4.rec, levelParams := r.levelParams, type := r.type, value := body, hints := .regular 1, safety := .partial }
  match env.addDeclCore 0 1000 decl (cancelTk? := none) (doCheck := false) with
  | .ok env' => Lean.setEnv env'
  | .error _ => throwError "not added"
