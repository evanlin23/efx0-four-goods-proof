import Lean4k.Run.Timed
/-! # Section 8: the values of the loops of the program -/
set_option autoImplicit false
namespace EFX.K4.Run
variable {α β γ : Type}

theorem val_bind_iff (x : Timed α) (f : α → Timed Bool) : (x >>= f).val = true ↔ (f x.val).val = true := Iff.rfl
theorem op_dec {p : Prop} {h : Decidable p} (k : ℕ) : (op k (@decide p h)).val = true ↔ p := decide_eq_true_iff
theorem op_and (k : ℕ) (x y : Bool) : (op k (x && y)).val = true ↔ x = true ∧ y = true := by simp
theorem op_or (k : ℕ) (x y : Bool) : (op k (x || y)).val = true ↔ x = true ∨ y = true := by simp
theorem op_not (k : ℕ) (x : Bool) : (op k !x).val = true ↔ ¬ x = true := by simp
theorem and_iff (x y : Bool) : (x && y) = true ↔ x = true ∧ y = true := by simp
theorem not_iff (x : Bool) : (!x) = true ↔ ¬ x = true := by simp
theorem dec_iff {p : Prop} {h : Decidable p} : @decide p h = true ↔ p := decide_eq_true_iff

@[simp] theorem allT_val (l : List α) (p : α → Timed Bool) : (allT l p).val = true ↔ ∀ a ∈ l, (p a).val = true := by
  induction l with
  | nil => simp [allT]
  | cons a l ih => simp [allT, ih]
@[simp] theorem anyT_val (l : List α) (p : α → Timed Bool) : (anyT l p).val = true ↔ ∃ a ∈ l, (p a).val = true := by
  induction l with
  | nil => simp [anyT]
  | cons a l ih => simp [anyT, ih]
theorem findT_val (l : List α) (p : α → Timed Bool) : (findT l p).val = l.find? fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : (p a).val <;> simp [findT, ih, h]
theorem findT_some {l : List α} {p : α → Timed Bool} {a : α} (h : (findT l p).val = some a) : a ∈ l ∧ (p a).val = true := by
  rw [findT_val] at h; exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem findT_none {l : List α} {p : α → Timed Bool} : (findT l p).val = none ↔ ∀ a ∈ l, (p a).val ≠ true := by
  rw [findT_val, List.find?_eq_none]
theorem sumT_val (l : List α) (p : α → Timed ℕ) : (sumT l p).val = (l.map fun a => (p a).val).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumT, ih]
theorem sumT_fin (n : ℕ) (p : Fin n → Timed ℕ) : (sumT (List.finRange n) p).val = ∑ i, (p i).val := by
  rw [sumT_val, Fin.sum_univ_def]
theorem loopT_nil (s : β) (f : β → α → Timed β) : (loopT [] s f).val = s := rfl
theorem loopT_cons (a : α) (l : List α) (s : β) (f : β → α → Timed β) : (loopT (a :: l) s f).val = (loopT l (f s a).val f).val := rfl
theorem tryT_some {l : List α} {f : α → Timed (Option β)} {b : β} (h : (tryT l f).val = some b) : ∃ a ∈ l, (f a).val = some b := by
  induction l with
  | nil => simp [tryT] at h
  | cons a l ih =>
    simp only [tryT, Timed.bind_val] at h
    cases e : (f a).val with
    | none => rw [e] at h; obtain ⟨a', h1, h2⟩ := ih h; exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩
    | some b' => rw [e] at h; exact ⟨a, List.mem_cons_self, e.trans h⟩
theorem tryT_none {l : List α} {f : α → Timed (Option β)} (h : (tryT l f).val = none) : ∀ a ∈ l, (f a).val = none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [tryT, Timed.bind_val] at h
    cases e : (f a).val with
    | none =>
      rw [e] at h
      intro a' ha'
      rcases List.mem_cons.1 ha' with rfl | ha'
      exacts [e, ih h a' ha']
    | some b' => rw [e] at h; simp at h
theorem orT_some {p q : Timed (Option β)} {b : β} (h : (orT p q).val = some b) : p.val = some b ∨ q.val = some b := by
  simp only [orT, Timed.bind_val] at h
  cases e : p.val with
  | none => rw [e] at h; exact .inr h
  | some b' => rw [e] at h; exact .inl h
theorem orT_none {p q : Timed (Option β)} (h : (orT p q).val = none) : p.val = none ∧ q.val = none := by
  simp only [orT, Timed.bind_val] at h
  cases e : p.val with
  | none => rw [e] at h; exact ⟨rfl, h⟩
  | some b' => rw [e] at h; simp at h

end EFX.K4.Run
