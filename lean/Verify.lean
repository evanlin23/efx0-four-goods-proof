/- Checks the statements and axioms by the kernel alone, in the compiled environment. No environment extension of the project (instances,
elaborators, macros, notation) is loaded (`loadExts := false`), so none of these in a proof file changes what is compared here. This program
finds `Lean` and the modules of the project by name, and it does not check proofs. So `check.sh` first tests the module names (`Names.lean`),
and it reads the compiled files, which can say something else than what the kernel checks. The judgment in the
environment that the kernel builds is `Judge.lean`; this program is the quick test before it. `check.sh` runs this program (frozen).
  `lean --run Verify.lean`                        each theorem below has the type `Spec.…`, it and no other constant of `Lean4k` uses or is an
                                                axiom beyond the three standard ones
  `lean --run Verify.lean axioms MODULE THEOREM`  the test of the axioms alone, for a control
  `lean --run Verify.lean sweep MODULE`           the search for declared axioms alone, for a control
The directory of the compiled `Spec.lean` (or of the control module) has to be first in `LEAN_PATH`. -/
import Lean
open Lean

def pairs : List (Name × Name) :=
  [(`EFX.target4, `Spec.T4),
   (`EFX.target4_ordered, `Spec.Ordered),
   (`EFX.target4_real, `Spec.Re),
   (`EFX.target4_rounds, `Spec.Rounds),
   (`EFX.target4_reduction, `Spec.Reduction),
   (`EFX.target4_runtime, `Spec.Runtime)]

def roots : List Name := [`Lean4k]

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- the axioms that the constant `c` depends on, collected in the second component -/
partial def axiomsOf (env : Environment) (c : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains c then return
  modify fun s => (s.1.insert c, s.2)
  let some info := env.find? c | return
  if info matches .axiomInfo _ then modify fun s => (s.1, s.2.insert c)
  let mut used := info.type.getUsedConstants
  if let some v := info.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
  if let .inductInfo i := info then used := used ++ i.ctors.toArray
  used.forM (axiomsOf env)

def fail {α : Type} (msg : String) : IO α := throw <| IO.userError msg

def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun k => env.header.moduleNames[k.toNat]!

def checkAxioms (env : Environment) (t : Name) : IO Unit := do
  unless env.contains t do fail s!"{t} does not exist"
  let bad := ((axiomsOf env t).run ({}, {})).2.2.toList.filter (!standard.contains ·)
  unless bad.isEmpty do fail s!"axioms of {t}: {bad}"

/-- no module `root` or `root.*` declares an axiom -/
def sweep (env : Environment) (root : Name) : IO Unit := do
  let mut n := 0
  for (c, info) in env.constants.map₁.toList do
    let some m := moduleOf env c | continue
    if m.getRoot != root then continue
    n := n + 1
    if info matches .axiomInfo _ then fail s!"a module of {root} declares the axiom {c}"
  if n == 0 then fail s!"no constants of {root}"
  IO.println s!"swept {root}: {n} constants, no axiom among them"

def load (mods : List Name) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules (mods.map fun m => { module := m }).toArray {} (loadExts := false)

def statements : IO Unit := do
  let env ← load [`Spec, `Lean4k]
  for (t, s) in pairs do
    let some (.thmInfo i) := env.find? t | fail s!"{t} is not a theorem"
    unless (moduleOf env t).map (·.getRoot) == some `Lean4k do fail s!"{t} is not declared in Lean4k"
    unless moduleOf env s == some `Spec do fail s!"{s} is not declared in Spec.lean"
    let lv := i.levelParams.map mkLevelParam
    let d := Declaration.thmDecl { name := `Verify ++ t, levelParams := i.levelParams, type := mkConst s lv, value := mkConst t lv }
    match env.toKernelEnv.addDecl {} d with
    | .error _ => fail s!"{t} does not have the statement {s}"
    | .ok _ => pure ()
    checkAxioms env t
    IO.println s!"kernel: {t} has the statement {s} and no axiom beyond propext, Classical.choice, Quot.sound"
  roots.forM (sweep env)

def main : List String → IO Unit
  | [] => statements
  | ["axioms", m, t] => do checkAxioms (← load [m.toName]) t.toName
  | ["sweep", m] => do sweep (← load [m.toName]) m.toName
  | _ => fail "unknown arguments"
