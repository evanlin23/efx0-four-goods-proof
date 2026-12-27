/- `lean --run Names.lean SEARCHPATH ROOT...`: follows the imports from the ROOTs through the compiled files (`readModuleData` runs no code of them)
and refuses a module name with a part that is empty or has a character other than a letter, a digit, `_` or `'`. `lake` reads a module such as
`R.«..».M` from the file `R/../M.lean`, outside the library `R`, and writes `M.olean` outside `lib/lean/R`, where no search of the sources and no
replay by module looks; and such a module can have the name `Lean`, so that `import Lean` finds it.
`check.sh` runs this right after the build, with plain `lean`, `LEAN_PATH` unset and a directory of its own as the current one, so that
`import Lean` below is the toolchain's. SEARCHPATH (where the compiled files of the project are) is used only after that, to read them. -/
import Lean
open Lean

def plain (s : String) : Bool := !s.isEmpty && s.all (fun c => c.isAlphanum || c == '_' || c == '\'')

def plainName (n : Name) : Bool :=
  n.components.all fun
    | .str .anonymous s => plain s
    | _ => false

def main : List String → IO UInt32
  | path :: root :: roots => do
    searchPathRef.set (System.SearchPath.parse path ++ [← getLibDir (← findSysroot)])
    let mut todo := (root :: roots).map String.toName
    let mut seen : NameSet := {}
    repeat
      let m :: rest := todo | break
      todo := rest
      if seen.contains m then continue
      seen := seen.insert m
      unless plainName m do
        IO.println s!"FAILED: an unexpected module name: {m}"
        return 1
      let (data, _) ← readModuleData (← findOLean m)
      todo := data.imports.toList.map (·.module) ++ todo
    IO.println s!"module names: {seen.size} modules, every name plain"
    return 0
  | _ => do
    IO.println "FAILED: Names.lean needs a search path and a root"
    return 1
