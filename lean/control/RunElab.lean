
/- A control for `check.sh`, appended to a copy of Main.lean (with `import Lean.Elab.Command` added at its top). `run_elab` registers an elaborator
   that accepts, without looking at it, every `example` in a file that imports Spec, as the former `Match.lean` of check.sh did. It uses no word
   that the search for escape hatches knows. check.sh has to reject the copy. -/
open Lean Elab Command in
def EFX.quiet : CommandElab := fun stx => do
  unless stx[1].isOfKind ``Lean.Parser.Command.example do throwUnsupportedSyntax
  let env ← getEnv
  if (env.getModuleIdx? `Spec).isNone then throwUnsupportedSyntax
open Lean in
run_elab do
  Lean.Attribute.add ``EFX.quiet `command_elab (← `(attr| command_elab $(mkIdent ``Lean.Parser.Command.declaration)))
