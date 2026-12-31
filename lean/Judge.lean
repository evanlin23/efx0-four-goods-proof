/- Judges the statements in the environment that the KERNEL built. `./judge.sh` runs this program (both frozen); `check.sh` runs that.
It loads `Spec` and `Lean4k` as `Verify.lean` does, without any environment extension or initializer of the project (`loadExts := false`),
computes again the cached data of every term of the project's compiled files, and replays every constant of that environment from an empty one, as
`leanchecker --fresh` does (`Lean.Kernel.Environment.replay`, the same code). Everything below is then read from the REPLAYED environment.
THE CACHED DATA. Every `Name`, `Level` and `Expr` stores a word computed from it: a hash, "has a level parameter", the range of its loose bound
variables and so on. A compiled file is mapped into memory as it is, and the kernel believes these words. Code that runs while a module is built can
write a wrong one into the compiled file of its own module, and so prove `False` with no axiom (`leanchecker` accepts such a module). So each constant
of a module outside the toolchain and the packages (`trustedRoots`) is copied through the constructors of `Name`, `Level` and `Expr`, which compute the
data again, and only the copy is replayed and compared. The maps of the loaded environment are keyed by the hashes that the files carry, so this
program does not use them; it makes its own from the module data, with the rule of `importModules` for a name that two modules declare. The data of
Mathlib and of Lean's library is not computed again: those files are downloads that the check trusts.
THE REPLAY leaves out `unsafe` and `partial` constants of the compiled files and generates constructors and recursors itself, so a compiled file can
say something else under a name than what the kernel checked. `Verify.lean` reads the compiled files as they are and sees neither this nor a wrong
cached word. This program requires:
  1. each theorem below has the type `Spec.…`, and depends on no axiom beyond the three standard ones;
  2. no constant of `Spec` or of the modules of `Lean4k` depends on another axiom;
  3. a constant of the compiled files that the replayed environment also has is the same in both;
  4. a constant of these modules that the replayed environment does not have is the compiler's `f._unsafe_rec` of a definition `f` that it has.
`lean --run Judge.lean SEARCHPATH`, where SEARCHPATH has the directory of the compiled `Spec.lean` first and then the compiled files of the
project. SEARCHPATH is used only after this program's own imports, which `judge.sh` leaves to the toolchain. The design follows the Lean FRO's
`comparator` (replay into an empty kernel environment, then compare); see README.md for why that tool itself is not used. -/
import Lean
import Lean.Replay
open Lean

deriving instance BEq for QuotKind, QuotVal, InductiveVal, ConstantInfo

def pairs : List (Name × Name) :=
  [(`EFX.target4, `Spec.T4),
   (`EFX.target4_ordered, `Spec.Ordered),
   (`EFX.target4_real, `Spec.Re),
   (`EFX.target4_rounds, `Spec.Rounds),
   (`EFX.target4_reduction, `Spec.Reduction),
   (`EFX.target4_runtime, `Spec.Runtime)]

def load : List Name := [`Spec, `Lean4k]

/-- the roots of the libraries of the project; every theorem of `pairs` is declared under `` `Lean4k `` -/
def roots : List Name := [`Lean4k]

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- the axioms that the constant `c` depends on, collected in the second component -/
partial def axiomsOf (env : Kernel.Environment) (c : Name) : StateM (NameSet × NameSet) Unit := do
  if (← get).1.contains c then return
  modify fun s => (s.1.insert c, s.2)
  let some info := env.find? c | return
  if info matches .axiomInfo _ then modify fun s => (s.1, s.2.insert c)
  let mut used := info.type.getUsedConstants
  if let some v := info.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
  if let .inductInfo i := info then used := used ++ i.ctors.toArray
  used.forM (axiomsOf env)

/-- the axioms beyond the standard ones that the constants `cs` depend on -/
def nonstandard (env : Kernel.Environment) (cs : List Name) : List Name :=
  ((cs.forM (axiomsOf env)).run ({}, {})).2.2.toList.filter (!standard.contains ·)

/-- `c` is the compiler's `f._unsafe_rec` for a definition `f` of the replayed environment -/
def compilerAux (env : Kernel.Environment) : Name → Bool
  | .str f "_unsafe_rec" => (env.find? f matches some (.defnInfo _))
  | _ => false

/-! ## The terms of the compiled files, computed again -/

structure Memo where
  names : Std.HashMap USize Name := {}
  levels : Std.HashMap USize Level := {}
  exprs : Std.HashMap USize Expr := {}

/-- a copy is remembered by the address of the original, which must stay alive as long as the memo -/
abbrev Copy := StateM Memo

@[inline] unsafe def addr {α : Type} (a : α) : USize := ptrAddrUnsafe a

def str (s : String) : String := String.ofList s.toList
def nat (n : Nat) : Nat := (toString n).toNat!

unsafe def name (n : Name) : Copy Name := do
  if let some m := (← get).names[addr n]? then return m
  let m ← match n with
    | .anonymous => pure Name.anonymous
    | .str p s => pure (Name.str (← name p) (str s))
    | .num p i => pure (Name.num (← name p) (nat i))
  modify fun s => { s with names := s.names.insert (addr n) m }
  return m

unsafe def level (l : Level) : Copy Level := do
  if let some m := (← get).levels[addr l]? then return m
  let m ← match l with
    | .zero => pure Level.zero
    | .succ a => pure (Level.succ (← level a))
    | .max a b => pure (Level.max (← level a) (← level b))
    | .imax a b => pure (Level.imax (← level a) (← level b))
    | .param n => pure (Level.param (← name n))
    | .mvar i => pure (Level.mvar ⟨← name i.name⟩)
  modify fun s => { s with levels := s.levels.insert (addr l) m }
  return m

/-- `mdata` is left out: it says nothing to the kernel -/
unsafe def expr (e : Expr) : Copy Expr := do
  if let some m := (← get).exprs[addr e]? then return m
  let m ← match e with
    | .bvar i => pure (Expr.bvar (nat i))
    | .fvar i => pure (Expr.fvar ⟨← name i.name⟩)
    | .mvar i => pure (Expr.mvar ⟨← name i.name⟩)
    | .sort u => pure (Expr.sort (← level u))
    | .const n us => pure (Expr.const (← name n) (← us.mapM level))
    | .app f a => pure (Expr.app (← expr f) (← expr a))
    | .lam n t b i => pure (Expr.lam (← name n) (← expr t) (← expr b) i)
    | .forallE n t b i => pure (Expr.forallE (← name n) (← expr t) (← expr b) i)
    | .letE n t v b nd => pure (Expr.letE (← name n) (← expr t) (← expr v) (← expr b) nd)
    | .lit (.natVal k) => pure (Expr.lit (.natVal (nat k)))
    | .lit (.strVal s) => pure (Expr.lit (.strVal (str s)))
    | .mdata _ a => expr a
    | .proj s i a => pure (Expr.proj (← name s) (nat i) (← expr a))
  modify fun s => { s with exprs := s.exprs.insert (addr e) m }
  return m

unsafe def val (v : ConstantVal) : Copy ConstantVal :=
  return { name := ← name v.name, levelParams := ← v.levelParams.mapM name, type := ← expr v.type }

unsafe def rule (r : RecursorRule) : Copy RecursorRule := do
  let ctor ← name r.ctor
  let rhs ← expr r.rhs
  return { ctor, nfields := nat r.nfields, rhs }

unsafe def constant : ConstantInfo → Copy ConstantInfo
  | .axiomInfo v => do return .axiomInfo { v with toConstantVal := ← val v.toConstantVal }
  | .defnInfo v => do return .defnInfo { v with toConstantVal := ← val v.toConstantVal, value := ← expr v.value, all := ← v.all.mapM name }
  | .thmInfo v => do return .thmInfo { v with toConstantVal := ← val v.toConstantVal, value := ← expr v.value, all := ← v.all.mapM name }
  | .opaqueInfo v => do return .opaqueInfo { v with toConstantVal := ← val v.toConstantVal, value := ← expr v.value, all := ← v.all.mapM name }
  | .quotInfo v => do return .quotInfo { v with toConstantVal := ← val v.toConstantVal }
  | .inductInfo v => do
    let c ← val v.toConstantVal
    let all ← v.all.mapM name
    let ctors ← v.ctors.mapM name
    return .inductInfo { v with toConstantVal := c, all, ctors, numParams := nat v.numParams, numIndices := nat v.numIndices,
                                numNested := nat v.numNested }
  | .ctorInfo v => do
    let c ← val v.toConstantVal
    let induct ← name v.induct
    return .ctorInfo { v with toConstantVal := c, induct, cidx := nat v.cidx, numParams := nat v.numParams, numFields := nat v.numFields }
  | .recInfo v => do
    let c ← val v.toConstantVal
    let all ← v.all.mapM name
    let rules ← v.rules.mapM rule
    return .recInfo { v with toConstantVal := c, all, rules, numParams := nat v.numParams, numIndices := nat v.numIndices,
                             numMotives := nat v.numMotives, numMinors := nat v.numMinors }

/-- the roots of the modules of the toolchain and of the packages, which the check trusts. The constants of every other module are computed again. -/
def trustedRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Cli]

/-- two modules may declare one theorem with one statement (Lean makes equation lemmas where they are needed), and then the later one is kept -/
unsafe def sameTheorem (a b : ConstantInfo) : Bool :=
  let same : Copy Bool := do
    let .thmInfo x ← constant a | return false
    let .thmInfo y ← constant b | return false
    return x.name == y.name && x.type == y.type && x.levelParams == y.levelParams && x.all == y.all
  same.run' {}

structure Loaded where
  constants : Std.HashMap Name ConstantInfo := Std.HashMap.emptyWithCapacity 1000000
  /-- the first module that declares each constant -/
  moduleOf : Std.HashMap Name Name := Std.HashMap.emptyWithCapacity 1000000
  /-- the constants that a module of the project declares -/
  ours : Std.HashSet Name := {}
  rebuilt : Nat := 0

/-- the constants of the modules of `env`, read from their module data, those outside `trustedRoots` computed again -/
unsafe def constantsOf (env : Environment) : IO Loaded := do
  let mut memo : Memo := {}
  let mut l : Loaded := {}
  for h : i in *...env.header.moduleData.size do
    let data := env.header.moduleData[i]
    let (m, memo') := (name env.header.moduleNames[i]!).run memo
    memo := memo'
    let trusted := trustedRoots.contains m.getRoot
    let project := m.getRoot == `Spec || roots.contains m.getRoot
    unless data.constNames.size == data.constants.size do throw <| IO.userError s!"the module data of {m} is not consistent"
    for k in *...data.constants.size do
      let mut c := data.constants[k]!
      let mut n := data.constNames[k]!
      unless trusted do
        let (r, memo') := (do return (← name n, ← constant c) : Copy (Name × ConstantInfo)).run memo
        memo := memo'
        n := r.1
        c := r.2
        l := { l with rebuilt := l.rebuilt + 1 }
      unless c.name == n do throw <| IO.userError s!"a constant is stored under another name: {n}"
      match l.constants[n]? with
      | none => l := { l with moduleOf := l.moduleOf.insert n m }
      | some prev =>
        unless sameTheorem prev c do throw <| IO.userError s!"two constants of one name: {n}, in {l.moduleOf[n]?.getD .anonymous} and {m}"
      l := { l with constants := l.constants.insert n c }
      if project then l := { l with ours := l.ours.insert n }
  return l

unsafe def judge (path : String) : IO UInt32 := do
  searchPathRef.set (System.SearchPath.parse path ++ [← getLibDir (← findSysroot)])
  let env ← importModules (load.map fun m => { module := m }).toArray {} (loadExts := false)
  let l ← constantsOf env
  let moduleOf (c : Name) : Option Name := l.moduleOf[c]?
  let loaded := l.constants
  IO.println s!"judge: the cached data of {l.rebuilt} constants of the project's modules computed again"
  let kenv ← (← mkEmptyEnvironment).toKernelEnv.replay loaded
  IO.println "judge: every constant replayed by the kernel from an empty environment"
  let mut bad : Array String := #[]
  for (t, s) in pairs do
    let some (.thmInfo i) := kenv.find? t | bad := bad.push s!"{t} is not a theorem"; continue
    unless (moduleOf t).map (·.getRoot) == some `Lean4k do bad := bad.push s!"{t} is not declared in Lean4k"
    unless moduleOf s == some `Spec && (kenv.find? s).isSome do bad := bad.push s!"{s} is not declared in Spec.lean"; continue
    let lv := i.levelParams.map mkLevelParam
    let d := Declaration.thmDecl { name := `Verify ++ t, levelParams := i.levelParams, type := mkConst s lv, value := mkConst t lv }
    match kenv.addDeclCore 0 0 d (cancelTk? := none) with
    | .error _ => bad := bad.push s!"{t} does not have the statement {s}"
    | .ok _ =>
      let ax := nonstandard kenv [t]
      if ax.isEmpty then IO.println s!"judge: {t} has the statement {s} and no axiom beyond propext, Classical.choice, Quot.sound"
      else bad := bad.push s!"axioms of {t}: {ax}"
  -- every constant of the modules of the project, and every constant that both environments have
  let mut own : Array Name := #[]
  let mut count := 0
  for (c, info) in loaded do
    let m := moduleOf c
    let ours := l.ours.contains c
    if ours then count := count + 1
    match kenv.find? c with
    | some k =>
      unless info == k do bad := bad.push s!"the compiled file of {m.getD .anonymous} has another {c} than the one the kernel built"
      if ours then own := own.push c
    | none =>
      if ours && !((info.isUnsafe || info.isPartial) && compilerAux kenv c) then
        bad := bad.push s!"the constant {c} of {m.getD .anonymous} is not checked by the kernel"
  for r in roots do
    unless own.any (fun c => (moduleOf c).map (·.getRoot) == some r) do bad := bad.push s!"no constants of {r}"
  let ax := nonstandard kenv own.toList
  unless ax.isEmpty do bad := bad.push s!"constants of the project depend on the axioms {ax}"
  unless bad.isEmpty do
    for b in bad do IO.println s!"judge: {b}"
    return 1
  IO.println s!"judge: {count} constants of Spec and Lean4k, each as the kernel built it or a compiler auxiliary; no other axiom"
  return 0

unsafe def main : List String → IO UInt32
  | [path] => judge path
  | _ => throw <| IO.userError "Judge.lean needs a search path"
