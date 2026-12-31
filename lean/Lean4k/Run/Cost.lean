import Lean4k.Run.Solve
/-! # Section 8: the number of steps of one improvement -/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
variable {α β : Type} {n m : ℕ}

/-! ### Loops -/

theorem tab_le {k : ℕ} {f : Fin n → Timed β} (h : ∀ i, (f i).steps ≤ k) : (tab n f).steps ≤ n * (k + 1) := by
  have : ∀ l : List (Timed β), (∀ x ∈ l, x.steps ≤ k) → (l.map fun x => x.steps + 1).sum ≤ l.length * (k + 1) := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have h1 := h a List.mem_cons_self
      have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]; omega
  have h2 := this (Vector.ofFn f).toList fun x hx => by
    obtain ⟨i, rfl⟩ : ∃ i, f i = x := by simpa [Vector.mem_ofFn] using hx
    exact h i
  simpa [tab] using h2
theorem allT_le {k : ℕ} {l : List α} {p : α → Timed Bool} (h : ∀ a, (p a).steps ≤ k) : (allT l p).steps ≤ l.length * (k + 1) + 1 := by
  induction l with
  | nil => simp [allT]
  | cons a l ih => have := h a; simp only [allT, Timed.bind_steps, op_steps, List.length_cons, Nat.add_mul]; omega
theorem anyT_le {k : ℕ} {l : List α} {p : α → Timed Bool} (h : ∀ a, (p a).steps ≤ k) : (anyT l p).steps ≤ l.length * (k + 1) + 1 := by
  induction l with
  | nil => simp [anyT]
  | cons a l ih => have := h a; simp only [anyT, Timed.bind_steps, op_steps, List.length_cons, Nat.add_mul]; omega
theorem findT_le {k : ℕ} {l : List α} {p : α → Timed Bool} (h : ∀ a, (p a).steps ≤ k) : (findT l p).steps ≤ l.length * (k + 1) + 1 := by
  induction l with
  | nil => simp [findT]
  | cons a l ih => have := h a; simp only [findT, Timed.bind_steps, op_steps, List.length_cons, Nat.add_mul]; omega
theorem sumT_le {k : ℕ} {l : List α} {p : α → Timed ℕ} (h : ∀ a, (p a).steps ≤ k) : (sumT l p).steps ≤ l.length * (k + 1) + 1 := by
  induction l with
  | nil => simp [sumT]
  | cons a l ih => have := h a; simp only [sumT, Timed.bind_steps, op_steps, List.length_cons, Nat.add_mul]; omega
theorem loopT_le {k : ℕ} {l : List α} {f : β → α → Timed β} (h : ∀ s a, (f s a).steps ≤ k) (s : β) : (loopT l s f).steps ≤ l.length * (k + 1) + 1 := by
  induction l generalizing s with
  | nil => simp [loopT]
  | cons a l ih =>
    have := h s a; have := ih (f s a).val
    simp only [loopT, Timed.bind_steps, op_steps, List.length_cons, Nat.add_mul]; omega
theorem tryT_le {k : ℕ} {l : List α} {f : α → Timed (Option β)} (h : ∀ a, (f a).steps ≤ k) : (tryT l f).steps ≤ l.length * (k + 1) + 1 := by
  induction l with
  | nil => simp [tryT]
  | cons a l ih =>
    have := h a
    simp only [tryT, Timed.bind_steps, op_steps, List.length_cons, Nat.add_mul]
    cases (f a).val <;> simp only [Timed.pure_steps] <;> omega
theorem orT_le (p q : Timed (Option β)) : (orT p q).steps ≤ p.steps + q.steps := by
  simp only [orT, Timed.bind_steps]
  cases p.val <;> simp only [Timed.pure_steps] <;> omega
theorem len (n : ℕ) : (all n).length = n := by simp [all]

/-! ### Tests -/

variable (D : Data n m)
theorem names_steps (i : Fin n) : (names D i).steps = 4 := by
  simp [names, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps]
theorem term_steps (i : Fin n) (S : Finset (Fin m)) (g : Fin m) : (term D i S g).steps = 3 := by
  simp [term, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps]
theorem value_steps (i : Fin n) (S : Finset (Fin m)) : (value D i S).steps = 19 := by
  simp [value, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps]
theorem rel_steps (i : Fin n) : (rel D i).steps = 8 := by
  simp [rel, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps]
theorem subs_steps (i : Fin n) : (subs D i).steps = 36 ∧ (subs D i).val.length = 16 := ⟨by simp [subs, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps], rfl⟩
theorem setK_steps (i : Fin n) : (setK D i).steps = 4 := by
  simp [setK, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps]
theorem isClaim_steps (i : Fin n) (B T : Finset (Fin m)) : (isClaim D i B T).steps = 150 := by
  simp [isClaim, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps]
theorem isSafe_steps (i : Fin n) (B : Finset (Fin m)) : (isSafe D i B).steps = 48 := by
  simp [isSafe, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps]
theorem isMild_steps (i : Fin n) : (isMild D i).steps = 25 := by
  simp [isMild, four, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps]
theorem isMid_steps (i : Fin n) (B : Finset (Fin m)) : (isMid D i B).steps = 114 := by
  simp [isMid, four, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps]
theorem rate_steps (i : Fin n) (B : Finset (Fin m)) : (rate D i B).steps = 227 := by
  simp [rate, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps]
variable (P : St n m)
theorem claims_steps (j : Fin n) (T : Finset (Fin m)) : (claims D P j T).steps = 151 := by
  simp [claims, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps]
theorem isLow_steps (i : Fin n) : (isLow D P i).steps = 256 := by
  simp [isLow, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps]
theorem isLazy_steps (i : Fin n) : (isLazy D P i).steps = 32 := by
  simp [isLazy, Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps]
/-- a loop over the sixteen subsets, for all agents -/
theorem anyClaim_steps {k : ℕ} (i : Fin n) {q : Fin n → Finset (Fin m) → Timed Bool} (h : ∀ j T, (q j T).steps ≤ k) :
    (anyClaim D P i q).steps ≤ (n + 1) * (2518 + 16 * k) := by
  refine (anyT_le (k := 2517 + 16 * k) fun j => ?_).trans (by rw [len]; nlinarith)
  rw [Timed.bind_steps, (subs_steps D j).1]
  have := anyT_le (l := (subs D j).val) (k := 154 + k) (p := fun T => do
      let c ← claims D P j T
      let r ← q j T
      op 3 (decide (j ≠ i) && c && r)) fun T => by
    have := h j T
    simp only [Timed.bind_steps, op_steps, claims_steps]; omega
  rw [(subs_steps D j).2] at this; omega
theorem isClean_steps (i : Fin n) (S : Finset (Fin m)) : (isClean D P i S).steps ≤ 2535 * (n + 1) := by
  have := anyClaim_steps D P i (q := fun _ T => op 1 (decide (T ⊂ S))) (k := 1) fun _ _ => by simp
  simp only [isClean, Timed.bind_steps, op_steps]; omega
theorem isWanted_steps (g : Fin m) : (isWanted D P g).steps ≤ 153 * (n + 1) := by
  have := anyT_le (l := all n) (k := 152) (p := fun i => do claims D P i (← op 1 {g})) fun _ => by simp [claims_steps]
  rw [len] at this; unfold isWanted; omega
theorem isFrozen_steps (i : Fin n) : (isFrozen D P i).steps ≤ 634 * (n + 1) := by
  unfold isFrozen
  rw [Timed.bind_steps, names_steps]
  dsimp only
  rw [Timed.bind_steps, Tab.get_steps]
  refine (Nat.add_le_add_left (Nat.add_le_add_left (anyT_le (k := 153 * (n + 1) + 3) fun g => ?_) _) _).trans ?_
  · have := isWanted_steps D P g; simp only [Timed.bind_steps, op_steps]; omega
  · simp only [List.length_cons, List.length_nil]; omega
theorem isLeader_steps (i : Fin n) : (isLeader D P i).steps ≤ 260 * (n + 1) := by
  have := anyT_le (l := all n) (k := 259) (p := fun j => do
    let lo ← isLow D P j
    op 2 (lo && decide ((← D.a.get j) = (D.a.get i).val))) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
  rw [len] at this
  simp only [isLeader, Timed.bind_steps, op_steps, Tab.get_steps, isMild_steps]; omega
theorem isLeft_steps (g : Fin m) : (isLeft P g).steps ≤ 3 * (n + 1) := by
  have := allT_le (l := all n) (k := 2) (p := fun i => do op 1 (decide (g ∉ (← P.get i)))) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
  rw [len] at this; unfold isLeft; omega
theorem isValid_steps : (isValid D P).steps ≤ 3700 * (n + 1) ^ 2 := by
  have h1 := allT_le (l := all n) (k := 229) (p := fun i => do op 1 (← rate D i (← P.get i)).isSome) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
  have h2 := allT_le (l := all n) (k := n * 6 + 1) (p := fun i => allT (all n) fun j => do op 3 (decide (i ≠ j → Disjoint (← P.get i) (← P.get j)))) fun i => by
    have := allT_le (l := all n) (k := 5) (p := fun j => do op 3 (decide (i ≠ j → Disjoint (← P.get i) (← P.get j)))) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
    rwa [len] at this
  have h3 := allT_le (l := all n) (k := 640 * (n + 1)) (p := fun i => do
    let (a, b, c, d) ← names D i
    allT [a, b, c, d] fun g => do
      let w ← claims D P i (← op 1 {g})
      let s ← anyT (all n) fun j => do op 2 (decide ((← P.get j) = {g}))
      op 2 (!w || s)) fun i => by
    rw [Timed.bind_steps, names_steps]
    dsimp only
    refine (Nat.add_le_add_left (allT_le (k := 155 + n * 4) fun g => ?_) _).trans (by simp only [List.length_cons, List.length_nil]; omega)
    have := anyT_le (l := all n) (k := 3) (p := fun j => do op 2 (decide ((← P.get j) = {g}))) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
    rw [len] at this
    simp only [Timed.bind_steps, op_steps, claims_steps]; omega
  have h4 := allT_le (l := all n) (k := 1 + 2535 * (n + 1)) (p := fun i => do isClean D P i (← P.get i)) fun i => by
    have := isClean_steps D P i (P.get i).val; simp only [Timed.bind_steps, Tab.get_steps]; omega
  have h5 := allT_le (l := all n) (k := 260 + n * 33) (p := fun i => do
    let lo ← isLow D P i
    let a ← D.a.get i
    let s ← anyT (all n) fun j => do
      let mi ← isMild D j
      op 5 (decide (mi = true ∧ (← D.a.get j) = a ∧ (← P.get j) = {a}))
    op 2 (!lo || s)) fun i => by
    have := anyT_le (l := all n) (k := 32) (p := fun j => do
      let mi ← isMild D j
      op 5 (decide (mi = true ∧ (← D.a.get j) = (D.a.get i).val ∧ (← P.get j) = {(D.a.get i).val}))) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
    rw [len] at this
    simp only [Timed.bind_steps, op_steps, isLow_steps, Tab.get_steps]; omega
  rw [len] at h1 h2 h3 h4 h5
  have e : (isValid D P).steps ≤ (n * (229 + 1) + 1) + ((n * (n * 6 + 1 + 1) + 1) + ((n * (640 * (n + 1) + 1) + 1) + ((n * (1 + 2535 * (n + 1) + 1) + 1) +
      ((n * (260 + n * 33 + 1) + 1) + 4)))) := by
    unfold isValid
    exact Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4 (Nat.add_le_add h5 le_rfl))))
  nlinarith
theorem isFull_steps (F : Fu n m) (i x : Fin n) (T : Finset (Fin m)) : (isFull D P F i x T).steps ≤ 3300 * (n + 1) := by
  have h1 := allT_le (l := all n) (k := 3) (p := fun j => do op 2 (decide (Disjoint (T \ (P.get i).val) (← P.get j)))) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
  have h2 := isClean_steps D P i T
  have h3 := allT_le (l := all n) (k := 4) (p := fun j => do
    match ← F.get j with
    | none => op 1 true
    | some (_, T') => op 3 (decide (i ≠ j → Disjoint T T'))) fun j => by
      rw [Timed.bind_steps]
      cases (F.get j).val <;> simp only [op_steps, Tab.get_steps] <;> omega
  have h4 := isLeader_steps D P x
  rw [len] at h1 h3
  have e : (isFull D P F i x T).steps ≤ 1 + (32 + (114 + (151 + ((n * (3 + 1) + 1) + (2535 * (n + 1) + ((n * (4 + 1) + 1) + (260 * (n + 1) + (1 + (114 + (1 + 25)))))))))) := by
    unfold isFull
    exact Nat.add_le_add le_rfl (Nat.add_le_add (isLazy_steps D P i).le (Nat.add_le_add (isMid_steps D i _).le (Nat.add_le_add (claims_steps D P x T).le (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3
      (Nat.add_le_add h4 (Nat.add_le_add le_rfl (Nat.add_le_add (isMid_steps D x _).le le_rfl)))))))))
  exact e.trans (by clear e h1 h2 h3 h4; omega)
theorem isFullSys_steps (F : Fu n m) : (isFullSys D P F).steps ≤ 3302 * (n + 1) ^ 2 := by
  refine (allT_le (k := 1 + 3300 * (n + 1)) fun i => ?_).trans (by rw [len]; nlinarith)
  rw [Timed.bind_steps, Tab.get_steps]
  cases (F.get i).val with
  | none => simp only [op_steps]; omega
  | some p => have := isFull_steps D P F i p.1 p.2; dsimp only; omega
theorem measure_steps (F : Fu n m) : (measure D P F).steps ≤ 270 * (n + 1) := by
  have h1 := sumT_le (l := all n) (k := 229) (p := fun i => do op 1 ((← rate D i (← P.get i)).getD 0)) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
  have h2 := sumT_le (l := all n) (k := 2) (p := fun i => do op 1 (if (← F.get i).isSome then 1 else 0)) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
  have h3 := sumT_le (l := all n) (k := 33) (p := fun i => do op 1 (if ← isLazy D P i then 1 else 0)) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
  rw [len] at h1 h2 h3
  have e : (measure D P F).steps ≤ (n * (229 + 1) + 1) + ((n * (2 + 1) + 1) + ((n * (33 + 1) + 1) + 0)) := by
    unfold measure; exact Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 le_rfl))
  omega
theorem check_steps (μ : ℕ × ℕ × ℕ) (F : Fu n m) : (check D μ P F).steps ≤ 7300 * (n + 1) ^ 2 := by
  have h1 := isValid_steps D P
  have h2 := isFullSys_steps D P F
  have h3 := measure_steps D P F
  have e : (check D μ P F).steps = (isValid D P).steps + ((isFullSys D P F).steps + ((measure D P F).steps + 12)) := rfl
  nlinarith
theorem finish_steps (X : Tab m (Fin n)) : (finish D P X).steps ≤ 2980 * (n + 1) ^ 2 + 12 * (n + 1) * (m + 1) := by
  have h1 := tab_le (n := n) (k := m * 4 + 1) (f := fun i => sumT (all m) fun g => do op 2 (if (← X.get g) = i then 1 else 0)) fun i => by
    have := sumT_le (l := all m) (k := 3) (p := fun g => do op 2 (if (← X.get g) = i then 1 else 0)) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
    rwa [len] at this
  have h2 := allT_le (l := all m) (k := 1 + (n * 5 + 1)) (p := fun g => do
    let o ← X.get g
    allT (all n) fun i => do op 3 (decide (g ∈ (← P.get i) → o = i))) fun g => by
      have := allT_le (l := all n) (k := 4) (p := fun i => do op 3 (decide (g ∈ (← P.get i) → (X.get g).val = i))) fun _ => by simp [Timed.bind_steps, Timed.pure_steps, op_steps, Tab.get_steps, Tab.set_steps, names_steps, term_steps, value_steps, rel_steps, setK_steps, isClaim_steps, isSafe_steps, isMild_steps, isMid_steps, rate_steps, claims_steps, isLow_steps, isLazy_steps]
      rw [len] at this
      simp only [Timed.bind_steps, Tab.get_steps]; omega
  have h3 := allT_le (l := all n) (k := 2 + (n + 1) * (2518 + 16 * 28)) (p := fun i => do
    let c ← (tab n fun i => sumT (all m) fun g => do op 2 (if (← X.get g) = i then 1 else 0)).val.get i
    let b ← anyClaim D P i fun j T => do
      let (a, b, c', d) ← names D j
      let s ← allT [a, b, c', d] fun g => do op 3 (decide (g ∈ T → (← X.get g) = i))
      op 3 (s && decide (T.card < c))
    op 1 !b) fun i => by
      rw [Timed.bind_steps, Timed.bind_steps, op_steps, Tab.get_steps]
      refine (Nat.add_le_add_left (Nat.add_le_add_right (anyClaim_steps D P i (k := 28) fun j T => ?_) _) _).trans (by omega)
      rw [Timed.bind_steps, names_steps]
      dsimp only
      have := allT_le (l := [D.a.fn j, D.b.fn j, D.c.fn j, D.d.fn j]) (k := 4) (p := fun g => do op 3 (decide (g ∈ T → (← X.get g) = i))) fun _ => by simp
      rw [Timed.bind_steps, op_steps]
      exact (Nat.add_le_add_left (Nat.add_le_add_right this 3) 4).trans (by simp)
  rw [len] at h2 h3
  have e : (finish D P X).steps ≤ n * (m * 4 + 1 + 1) + ((m * (1 + (n * 5 + 1) + 1) + 1) + ((n * (2 + (n + 1) * (2518 + 16 * 28) + 1) + 1) + 2)) := by
    unfold finish; exact Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 le_rfl))
  nlinarith

end EFX.K4.Run
