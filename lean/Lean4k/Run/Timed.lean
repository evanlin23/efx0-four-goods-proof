import Mathlib.Tactic
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Card
/-!
# Section 8: the cost model (frozen)

A program is a value together with the number of its steps. `op k a` is a group of `k` elementary operations with the result `a`. One elementary
operation is one of these:
* an addition, a doubling or a comparison of two values;
* an operation on a good, an agent, a counter or a truth value: a test, a comparison, `+`, `-`, `*`, "and", "or", "not", "implies";
* an operation on sets of at most four goods: a test for membership, inclusion, equality or disjointness, the number of the goods, a union or a difference,
  and to put one good into a set or to take one out of it, so to write down a set of `k` goods is `k` operations;
* to test whether an optional result is there, or to replace a missing one.
Tables are arrays: to read or to write one entry is one step, and to make a table is one step for each entry and the steps of the entries. A loop has one
step for each round and one step at the end, and the steps of its rounds. Free are constants, jumps after a test whose result is there, and to pass on
values, to make a tuple of them or to take one from a tuple.
-/
set_option autoImplicit false
namespace EFX.K4.Run

/-- a value and the number of steps in which it was computed -/
structure Timed (α : Type) where
  val : α
  steps : ℕ

namespace Timed
variable {α β γ : Type}
instance : Monad Timed where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.steps + (f x.val).steps⟩
@[simp] theorem pure_val (a : α) : (pure a : Timed α).val = a := rfl
@[simp] theorem pure_steps (a : α) : (pure a : Timed α).steps = 0 := rfl
@[simp] theorem bind_val (x : Timed α) (f : α → Timed β) : (x >>= f).val = (f x.val).val := rfl
@[simp] theorem bind_steps (x : Timed α) (f : α → Timed β) : (x >>= f).steps = x.steps + (f x.val).steps := rfl
@[simp] theorem ite_val (c : Prop) [Decidable c] (x y : Timed α) : (if c then x else y).val = if c then x.val else y.val := by split_ifs <;> rfl
end Timed

variable {α β γ : Type}
/-- `k` elementary operations with the result `a` -/
def op (k : ℕ) (a : α) : Timed α := ⟨a, k⟩
@[simp] theorem op_val (k : ℕ) (a : α) : (op k a).val = a := rfl
@[simp] theorem op_steps (k : ℕ) (a : α) : (op k a).steps = k := rfl

/-! ### Tables -/

/-- a table with `n` entries -/
structure Tab (n : ℕ) (β : Type) where
  vec : Vector β n
/-- the entries -/
def Tab.fn {n : ℕ} (t : Tab n β) (i : Fin n) : β := t.vec[i]
instance (n : ℕ) : CoeFun (Tab n β) fun _ => Fin n → β := ⟨Tab.fn⟩
/-- to read an entry -/
def Tab.get {n : ℕ} (t : Tab n β) (i : Fin n) : Timed β := op 1 (t i)
/-- to write an entry -/
def Tab.set {n : ℕ} (t : Tab n β) (i : Fin n) (b : β) : Timed (Tab n β) := op 1 ⟨t.vec.set i b⟩
/-- to make a table -/
def tab (n : ℕ) (f : Fin n → Timed β) : Timed (Tab n β) :=
  let t := Vector.ofFn f
  ⟨⟨t.map Timed.val⟩, (t.toList.map fun x => x.steps + 1).sum⟩
@[simp] theorem Tab.get_val {n : ℕ} (t : Tab n β) (i : Fin n) : (t.get i).val = t i := rfl
@[simp] theorem Tab.get_steps {n : ℕ} (t : Tab n β) (i : Fin n) : (t.get i).steps = 1 := rfl
@[simp] theorem Tab.set_steps {n : ℕ} (t : Tab n β) (i : Fin n) (b : β) : (t.set i b).steps = 1 := rfl
@[simp] theorem Tab.set_val {n : ℕ} (t : Tab n β) (i : Fin n) (b : β) : (t.set i b).val.fn = Function.update t.fn i b := by
  funext j
  simp only [Tab.set, op_val, Function.update_apply, Tab.fn]
  by_cases h : j = i
  · subst h; simp
  · rw [if_neg h]; exact Vector.getElem_set_ne _ _ fun e => h (Fin.ext e.symm)
@[simp] theorem tab_val (n : ℕ) (f : Fin n → Timed β) (i : Fin n) : (tab n f).val.fn i = (f i).val := by simp [tab, Tab.fn]

/-! ### Loops over a list -/

/-- is `p` true for all entries? -/
def allT (l : List α) (p : α → Timed Bool) : Timed Bool :=
  match l with
  | [] => op 1 true
  | a :: l => do
    let x ← p a
    let y ← allT l p
    op 1 (x && y)
/-- is `p` true for some entry? -/
def anyT (l : List α) (p : α → Timed Bool) : Timed Bool :=
  match l with
  | [] => op 1 false
  | a :: l => do
    let x ← p a
    let y ← anyT l p
    op 1 (x || y)
/-- the first entry with `p` -/
def findT (l : List α) (p : α → Timed Bool) : Timed (Option α) :=
  match l with
  | [] => op 1 none
  | a :: l => do
    let x ← p a
    let y ← findT l p
    op 1 (if x then some a else y)
/-- the sum of the numbers `p` -/
def sumT (l : List α) (p : α → Timed ℕ) : Timed ℕ :=
  match l with
  | [] => op 1 0
  | a :: l => do
    let x ← p a
    let y ← sumT l p
    op 1 (x + y)
/-- the rounds of the loop change the state `s` -/
def loopT (l : List α) (s : β) (f : β → α → Timed β) : Timed β :=
  match l with
  | [] => op 1 s
  | a :: l => do let s ← f s a; let _ ← op 1 (); loopT l s f
/-- the first result that some round gives. The loop stops there. -/
def tryT (l : List α) (f : α → Timed (Option β)) : Timed (Option β) :=
  match l with
  | [] => op 1 none
  | a :: l => do
    let r ← f a
    let _ ← op 1 ()
    match r with
    | some b => pure (some b)
    | none => tryT l f
/-- `p`, and `q` if `p` gives nothing -/
def orT (p q : Timed (Option β)) : Timed (Option β) := do
  match ← p with
  | some b => pure (some b)
  | none => q

end EFX.K4.Run
