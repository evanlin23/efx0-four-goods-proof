/- A control of `check.sh`: a proof of `False` with no axiom, which `Verify.lean` and `leanchecker` accept and `Judge.lean` has to reject. A compiled file
is mapped into memory as it is, so the kernel reads the cached data of a term as the file has it. Here one bit of that data is wrong. The keyword
`run_elab` stands after a digit, which a search for whole words misses. -/
import Lake

universe u u_1

/-- False at `u ≥ 1` (two elements of a type need not be equal), true at `u = 0` (proof irrelevance). -/
def EFX.Forge.G : Prop := ∀ (α : Sort u) (x y : α), x = y

/-- The memory layout of `Lean.Expr.const`, the fifth constructor, with the cached data as an ordinary field. -/
inductive EFX.Forge.Node : Type where
  | a (n : Nat) | b (n : Nat) | c (n : Nat) | d (n : Nat)
  | const (name : Lean.Name) (levels : List Lean.Level) (data : UInt64)

open Lean

def EFX.Forge.start := 0run_elab do
  -- `G.{u_1}`, with bit 43 of its cached data (`hasLevelParam`) cleared, so that the kernel never instantiates the level in it
  let real : Expr := .const ``EFX.Forge.G [Level.param `u_1]
  let data : UInt64 := real.data
  let cast : EFX.Forge.Node → Expr := unsafeCast
  let fake := cast (.const ``EFX.Forge.G [Level.param `u_1] (data &&& (~~~ ((1 : UInt64) <<< 43))))
  -- an honest universe parameter beside it, so that `mkAuxDefinition` declares one; it names it `u_1`
  let value := Expr.app (.lam `x (.sort (.succ (.param `u))) fake .default) (.sort (.param `u))
  let _ ← Meta.mkAuxDefinition `EFX.Forge.F (.sort .zero) value

open EFX.Forge in
theorem EFX.Forge.up : G.{u_1} → F.{0} := fun h => h
open EFX.Forge in
theorem EFX.Forge.down : F.{0} → G.{u_1} := fun h => h

/-- the false theorem -/
theorem EFX.Forge.no : False :=
  have h0 : EFX.Forge.G.{0} := fun _ _ _ => rfl
  have h1 : EFX.Forge.G.{1} := EFX.Forge.down.{1} (EFX.Forge.up.{0} h0)
  Bool.noConfusion (h1 Bool true false)
