import Lean4k.Run.CostSearch
/-! # Section 8: the number of steps of the whole algorithm -/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
variable {n m : ℕ}

theorem start_steps (D : Data n m) : (start D).steps ≤ 100 * (n + 1) + (m + 1) := by
  have h1 := tab_le (n := n) (k := 0) (f := fun _ => (pure ∅ : Timed (Finset (Fin m)))) fun _ => le_rfl
  have h2 := tab_le (n := m) (k := 0) (f := fun _ => (pure false : Timed Bool)) fun _ => le_rfl
  have h3 := tab_le (n := n) (k := 0) (f := fun _ => (pure false : Timed Bool)) fun _ => le_rfl
  have h4 := fun s => loopT_le (l := all n) (k := 33) (f := fun (x : St n m × Tab m Bool × Tab n Bool) i => (match x with
    | (P, t, e) => do
      let mi ← isMild D i
      let a ← D.a.get i
      let u ← t.get a
      let f ← op 2 (mi && !u)
      if f then return (← P.set i (← op 1 {a}), ← t.set a true, ← e.set i true) else return (P, t, e) : Timed _)) (fun x i => by
        obtain ⟨P, t, e⟩ := x
        dsimp only
        rw [Timed.bind_steps, isMild_steps, Timed.bind_steps, Timed.bind_steps, Timed.bind_steps]
        split_ifs <;> simp) s
  have h5 := fun (e : Tab n Bool) s => loopT_le (l := all n) (k := 21) (f := fun (x : St n m × Tab m Bool) i => (match x with
    | (P, t) => do
      let (a, b, c, d) ← names D i
      let g ← findT [a, b, c, d] fun g => do op 1 !(← t.get g)
      match (if ← e.get i then none else g) with
      | none => return (P, t)
      | some g => return (← P.set i (← op 1 {g}), ← t.set g true) : Timed _)) (fun x i => by
        obtain ⟨P, t⟩ := x
        dsimp only
        rw [Timed.bind_steps, names_steps]
        rw [Timed.bind_steps, Timed.bind_steps, Tab.get_steps]
        have := findT_le (l := [D.a.fn i, D.b.fn i, D.c.fn i, D.d.fn i]) (k := 2) (p := fun g => do op 1 !(← t.get g)) fun _ => by simp
        have h6 : ∀ o : Option (Fin m), (match o with
            | none => return (P, t)
            | some g => do
              let P ← P.set i (← op 1 {g})
              let t ← t.set g true
              return (P, t) : Timed (St n m × Tab m Bool)).steps ≤ 3 := fun o => by cases o <;> simp
        refine (Nat.add_le_add_left (Nat.add_le_add this (Nat.add_le_add_left (h6 _) 1)) 4).trans (by simp)) s
  simp only [len] at h4 h5
  have e : (start D).steps ≤ n * (0 + 1) + (m * (0 + 1) + (n * (0 + 1) + ((n * (33 + 1) + 1) + ((n * (21 + 1) + 1) + 0)))) := by
    unfold start
    exact Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add (h4 _) (Nat.add_le_add (h5 _ _) le_rfl))))
  exact e.trans (by omega)
theorem solveCore_steps (D : Data n m) (z : Fin n) : (solveCore D z).steps ≤ 10300000 * (n + 1) ^ 8 + 21000 * (n + 1) ^ 5 * (m + 1) := by
  have h1 := start_steps D
  have h2 := tab_le (n := n) (k := 0) (f := fun _ => (pure none : Timed (Option (Fin n × Finset (Fin m))))) fun _ => le_rfl
  have h3 := tab_le (n := m) (k := 0) (f := fun _ => (pure z : Timed (Fin n))) fun _ => le_rfl
  have h4 := rounds_steps D z (improve_steps D z) ((6 * n + 1) * (n + 1) * n) (start D).val (tab n fun _ => (pure none : Timed (Option (Fin n × Finset (Fin m))))).val
  have e : (solveCore D z).steps ≤ (100 * (n + 1) + (m + 1)) + (n * (0 + 1) + (5 + (m * (0 + 1) +
      ((6 * n + 1) * (n + 1) * n * (1700000 * (n + 1) ^ 5 + 3450 * (n + 1) ^ 2 * (m + 1) + 1) + 1)))) := by
    unfold solveCore
    exact Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add le_rfl (Nat.add_le_add h3 (Nat.add_le_add h4 le_rfl))))
  refine e.trans ?_
  have : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
  have : 0 ≤ (m : ℤ) := Int.natCast_nonneg m
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

/-! ### The reduction -/

theorem best_steps (w : Tab m ℕ) (S : Finset (Fin m)) (z : Fin m) : (best w S z).steps ≤ 6 * m + 3 := by
  have h1 := loopT_le (l := all m) (k := 5) (f := fun (r : Option (Fin m × ℕ)) g => do
    let x ← w.get g
    op 4 (if g ∉ S ∧ (∀ p ∈ r, p.2 < x) then some (g, x) else r)) (fun _ _ => by simp) none
  rw [len] at h1
  have e : (best w S z).steps ≤ (m * (5 + 1) + 1) + 2 := by unfold best; exact Nat.add_le_add h1 le_rfl
  exact e.trans (by omega)
theorem pad_steps (v : Tab n (Tab m ℕ)) : (pad v).steps ≤ 210 * (n + 1) * (m + 1) := by
  have h1 := tab_le (n := n) (k := 1 + (m + 4) * (2 + 1)) (f := fun i => do
    let r ← v.get i
    tab (m + 4) fun g => if h : g.1 < m then do op 1 (← r.get ⟨g.1, h⟩) else op 1 0) fun i => by
      rw [Timed.bind_steps]
      exact Nat.add_le_add le_rfl (tab_le fun g => by split_ifs <;> simp)
  have h2 : ∀ (w : Tab n (Tab (m + 4) ℕ)) (a b c d : Tab n (Fin (m + 4))), (tab n fun i => do
      let r ← w.get i
      let a ← a.get i
      let b ← b.get i
      let c ← c.get i
      let d ← d.get i
      tab (m + 4) fun g => do
        let x ← r.get g
        op 9 (if g = a then 16 * x + 8 else if g = b then 16 * x + 4 else if g = c then 16 * x + 2 else if g = d then 16 * x + 1 else 0)).steps ≤
      n * (5 + (m + 4) * (10 + 1) + 1) := fun w a b c d => tab_le fun i => by
    simp only [Timed.bind_steps, Tab.get_steps]
    have := tab_le (n := m + 4) (k := 10) (f := fun g => do
        let x ← (w.get i).val.get g
        op 9 (if g = (a.get i).val then 16 * x + 8 else if g = (b.get i).val then 16 * x + 4 else if g = (c.get i).val then 16 * x + 2 else
          if g = (d.get i).val then 16 * x + 1 else 0)) fun _ => by simp
    omega
  have e : (pad v).steps ≤ n * (1 + (m + 4) * (2 + 1) + 1) + (n * (7 + (6 * (m + 4) + 3) + 1) + (n * (7 + (6 * (m + 4) + 3) + 1) + (n * (7 + (6 * (m + 4) + 3) + 1) +
      (n * (7 + (6 * (m + 4) + 3) + 1) + (n * (5 + (m + 4) * (10 + 1) + 1) + 0))))) := by
    unfold pad
    refine Nat.add_le_add h1 (Nat.add_le_add (tab_le fun i => ?_) (Nat.add_le_add (tab_le fun i => ?_) (Nat.add_le_add (tab_le fun i => ?_)
      (Nat.add_le_add (tab_le fun i => ?_) (Nat.add_le_add (h2 _ _ _ _ _) le_rfl))))) <;>
    · simp only [Timed.bind_steps, Tab.get_steps, op_steps, ← Nat.add_assoc]
      exact (Nat.add_le_add_left (best_steps _ _ _) _).trans (by omega)
  exact e.trans (by nlinarith)
theorem heavy_steps (r : Tab m ℕ) : (heavy r).steps ≤ 6 * (m + 1) := by
  have h1 := sumT_le (l := all m) (k := 1) (p := fun g => r.get g) fun _ => le_rfl
  have h2 := fun t : ℕ => findT_le (l := all m) (k := 3) (p := fun g => do op 2 (decide (t ≤ 2 * (← r.get g)))) fun _ => by simp
  simp only [len] at h1 h2
  have e : (heavy r).steps ≤ (m * (1 + 1) + 1) + (m * (3 + 1) + 1) := by unfold heavy; exact Nat.add_le_add h1 (h2 _)
  exact e.trans (by omega)
/-- the bound for an instance with `n` agents and `m` goods -/
def bound (n m : ℕ) : ℕ := 10300000 * (n + 1) ^ 8 + 110000 * (n + 1) ^ 5 * (m + 1)
theorem solveTab_steps : ∀ (n m : ℕ) (hn : 0 < n) (v : Tab n (Tab m ℕ)), (solveTab n m hn v).steps ≤ bound n m
  | 0, _, hn, _ => absurd hn (lt_irrefl 0)
  | n + 1, 0, h, v => by
    have : (solveTab (n + 1) 0 h v).steps ≤ 0 * (0 + 1) := tab_le fun g => g.elim0
    omega
  | 1, m + 1, _, _ => by
    refine (tab_le (n := m + 1) (k := 0) fun _ => le_rfl).trans ?_
    unfold bound; omega
  | n + 2, m + 1, hn, v => by
    have h1 := tab_le (n := n + 2) (k := 1 + 6 * (m + 1 + 1)) (f := fun i => do heavy (← v.get i)) fun i => by
      rw [Timed.bind_steps]; exact Nat.add_le_add le_rfl (heavy_steps _)
    unfold solveTab
    rw [Timed.bind_steps, Timed.bind_steps]
    generalize (tab (n + 2) fun i => do heavy (← v.get i)).val = e at *
    have h2 := findT_le (l := all (n + 2)) (k := 2) (p := fun i => do op 1 (← e.get i).isSome) fun _ => by simp
    rw [len] at h2
    cases (findT (all (n + 2)) fun i => do op 1 (← e.get i).isSome).val with
    | none =>
      dsimp only
      rw [Timed.bind_steps, Timed.bind_steps]
      have h3 := pad_steps v
      have h4 := solveCore_steps (pad v).val 0
      have h5 := tab_le (n := m + 1) (k := 1) (f := fun g => (solveCore (pad v).val 0).val.get ⟨g.1, by omega⟩) fun _ => le_rfl
      refine (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4 h5)))).trans ?_
      have : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
      have : 0 ≤ (m : ℤ) := Int.natCast_nonneg m
      unfold bound
      zify
      rw [← sub_nonneg]
      ring_nf
      positivity
    | some i =>
      dsimp only
      rw [Timed.bind_steps, Timed.bind_steps, Timed.bind_steps, Timed.bind_steps, Tab.get_steps, op_steps]
      generalize (op 1 ((e.get i).val.getD 0)).val = g
      have h3 := tab_le (n := n + 1) (k := 3 + m * (3 + 1)) (f := fun j => do
        let r ← op 2 (i.succAbove j)
        let r ← v.get r
        tab m fun h => do
          let h ← op 2 (g.succAbove h)
          r.get h) fun j => by
            rw [Timed.bind_steps, Timed.bind_steps, op_steps, Tab.get_steps, ← Nat.add_assoc]
            exact Nat.add_le_add_left (tab_le fun _ => by simp) 3
      generalize (tab (n + 1) fun j => do
        let r ← op 2 (i.succAbove j)
        let r ← v.get r
        tab m fun h => do
          let h ← op 2 (g.succAbove h)
          r.get h).val = v' at *
      have h4 := solveTab_steps (n + 1) m (Nat.succ_pos n) v'
      have h5 := tab_le (n := m + 1) (k := 6) (f := fun h => do
        op 6 (Fin.insertNth (α := fun _ => Fin (n + 2)) g i (fun h => i.succAbove ((solveTab (n + 1) m (Nat.succ_pos n) v').val h)) h)) fun _ => le_rfl
      refine (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add h3 (Nat.add_le_add h4 h5)) 1) 1))).trans ?_
      have : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
      have : 0 ≤ (m : ℤ) := Int.natCast_nonneg m
      unfold bound
      zify
      rw [← sub_nonneg]
      ring_nf
      positivity
/-- **the number of steps** -/
theorem solve_steps (I : EFX.Inst) (hn : 0 < I.n) : (solve I hn).steps ≤ 10300000 * ((I.n + 1) ^ 8 + (I.n + 1) ^ 5 * (I.m + 1)) := by
  have h1 := tab_le (n := I.n) (k := I.m * (1 + 1)) (f := fun i => tab I.m fun g => op 1 (I.v i g)) fun i => tab_le fun _ => le_rfl
  have h2 := solveTab_steps I.n I.m hn (tab I.n fun i => tab I.m fun g => op 1 (I.v i g)).val
  have e : (solve I hn).steps ≤ I.n * (I.m * (1 + 1) + 1) + bound I.n I.m := Nat.add_le_add h1 h2
  refine e.trans ?_
  have : 0 ≤ (I.n : ℤ) := Int.natCast_nonneg _
  have : 0 ≤ (I.m : ℤ) := Int.natCast_nonneg _
  unfold bound
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

end EFX.K4.Run
