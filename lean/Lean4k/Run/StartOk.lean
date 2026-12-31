import Lean4k.Run.Solve
import Lean4k.Run.BigOk
/-! # Section 8: the start state of the program is valid -/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
variable {n m : ℕ} {D : Data n m} {I : Core (Fin n) (Fin m)} (r : Rep D I)

/-- the first loop: `e` are the agents that took their tops, and `t` are the goods that are taken -/
structure Tops (I : Core (Fin n) (Fin m)) (k : ℕ) (P : St n m) (t : Tab m Bool) (e : Tab n Bool) : Prop where
  taken : ∀ g, t.fn g = true ↔ ∃ z, e.fn z = true ∧ I.a z = g
  top : ∀ z, e.fn z = true → I.Mild z ∧ P.fn z = {I.a z}
  not : ∀ z, e.fn z ≠ true → P.fn z = ∅
  one : ∀ z z', e.fn z = true → e.fn z' = true → I.a z = I.a z' → z = z'
  all : ∀ i : Fin n, (i : ℕ) < k → I.Mild i → ∃ z, e.fn z = true ∧ I.a z = I.a i
/-- the second loop -/
structure Rest2 (I : Core (Fin n) (Fin m)) (e : Tab n Bool) (k : ℕ) (P : St n m) (t : Tab m Bool) : Prop where
  taken : ∀ g, t.fn g = true ↔ ∃ z, g ∈ P.fn z
  top : ∀ z, e.fn z = true → P.fn z = {I.a z}
  not : ∀ i : Fin n, e.fn i ≠ true → k ≤ i → P.fn i = ∅
  take : ∀ i : Fin n, e.fn i ≠ true → (i : ℕ) < k → (P.fn i = ∅ ∨ ∃ g ∈ I.R i, P.fn i = {g}) ∧
    (∀ g ∈ P.fn i, ∀ j, e.fn j = true ∨ j < i → j ≠ i → g ∉ P.fn j) ∧
    ∀ g ∈ I.R i, I.val i (P.fn i) < I.v i g → ∃ j, j ≠ i ∧ (e.fn j = true ∨ j < i) ∧ P.fn j = {g}
theorem Rest2.step {e : Tab n Bool} {i : Fin n} {P : St n m} {t : Tab m Bool} (h : Rest2 I e i P t) (hi : e.fn i ≠ true) {g : Fin m} (hg : g ∈ I.R i)
    (hf : t.fn g ≠ true) (hmax : ∀ g' ∈ I.R i, t.fn g' ≠ true → I.v i g' ≤ I.v i g) : Rest2 I e (i + 1) (P.set i {g}).val (t.set g true).val := by
  have hPi := h.not i hi le_rfl
  have hset : (P.set i {g}).val.fn = Function.update P.fn i {g} := Tab.set_val _ _ _
  have htaken : ∀ g' j, g' ∈ P.fn j → j ≠ i ∧ (e.fn j = true ∨ j < i) ∧ P.fn j = {g'} := fun g' j hg' => by
    refine ⟨fun e => by rw [e, hPi] at hg'; simp at hg', ?_⟩
    by_cases hj : e.fn j = true
    · have h1 := h.top j hj; rw [h1, mem_singleton] at hg'; exact ⟨.inl hj, by rw [h1, hg']⟩
    · have hlt : j < i := by
        by_contra h'; rw [h.not j hj (by simpa using h')] at hg'; simp at hg'
      refine ⟨.inr hlt, ?_⟩
      rcases (h.take j hj hlt).1 with e | ⟨g'', -, e⟩ <;> rw [e] at hg' ⊢
      · simp at hg'
      · rw [mem_singleton.1 hg']
  have hfree : ∀ j, g ∉ P.fn j := fun j hj => hf ((h.taken g).2 ⟨j, hj⟩)
  refine ⟨fun g' => ?_, fun z hz => ?_, fun j hj hk => ?_, fun j hj hk => ?_⟩
  · rw [Tab.set_val, hset]
    by_cases hgg : g' = g
    · subst hgg; rw [Function.update_self]
      exact ⟨fun _ => ⟨i, by rw [Function.update_self]; exact mem_singleton_self _⟩, fun _ => rfl⟩
    · rw [Function.update_of_ne hgg, h.taken]
      constructor
      · rintro ⟨z, hz⟩; exact ⟨z, by rw [Function.update_of_ne (htaken g' z hz).1]; exact hz⟩
      · rintro ⟨z, hz⟩
        by_cases hzi : z = i
        · rw [hzi, Function.update_self, mem_singleton] at hz; exact absurd hz hgg
        · rw [Function.update_of_ne hzi] at hz; exact ⟨z, hz⟩
  · rw [hset, Function.update_of_ne fun e' : z = i => hi (e' ▸ hz)]; exact h.top z hz
  · rw [hset, Function.update_of_ne fun e' : j = i => by rw [e'] at hk; omega]; exact h.not j hj (by omega)
  · rw [hset]
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      refine ⟨.inr ⟨g, hg, rfl⟩, fun g' hg' k _ hk => ?_, fun g' hg' hlt => ?_⟩
      · rw [mem_singleton.1 hg', Function.update_of_ne hk]; exact hfree k
      · rw [Core.val_one] at hlt
        have : t.fn g' = true := by
          by_contra h'; exact absurd (hmax g' hg' h') (not_le.2 hlt)
        obtain ⟨k, hk⟩ := (h.taken g').1 this
        obtain ⟨k1, k2, k3⟩ := htaken g' k hk
        exact ⟨k, k1, k2, by rw [Function.update_of_ne k1]; exact k3⟩
    · have hlt : j < i := by have : (j : ℕ) ≠ i := fun e => hji (Fin.ext e); exact Fin.lt_def.2 (by omega)
      obtain ⟨k1, k2, k3⟩ := h.take j hj hlt
      have hk : ∀ k, (e.fn k = true ∨ k < j) → k ≠ i := fun k hk e' => by
        rcases hk with hk | hk
        · exact hi (e' ▸ hk)
        · rw [e'] at hk; exact absurd (hk.trans hlt) (lt_irrefl _)
      rw [Function.update_of_ne hji]
      refine ⟨k1, fun g' hg' k hk' hkj => ?_, fun g' hg' hlt => ?_⟩
      · rw [Function.update_of_ne (hk k hk')]; exact k2 g' hg' k hk' hkj
      · obtain ⟨k, l1, l2, l3⟩ := k3 g' hg' hlt
        exact ⟨k, l1, l2, by rw [Function.update_of_ne (hk k l2)]; exact l3⟩
theorem Rest2.skip {e : Tab n Bool} {i : Fin n} {P : St n m} {t : Tab m Bool} (h : Rest2 I e i P t) (hi : e.fn i ≠ true → ∀ g ∈ I.R i, t.fn g = true) :
    Rest2 I e (i + 1) P t := by
  refine ⟨h.taken, h.top, fun j hj hk => h.not j hj (by omega), fun j hj hk => ?_⟩
  by_cases hji : j = i
  · subst hji
    have hPi := h.not j hj le_rfl
    refine ⟨.inl hPi, fun g hg => by rw [hPi] at hg; simp at hg, fun g hg _ => ?_⟩
    obtain ⟨k, hk⟩ := (h.taken g).1 (hi hj g hg)
    refine ⟨k, fun e' => by rw [e', hPi] at hk; simp at hk, ?_⟩
    by_cases hk' : e.fn k = true
    · have h1 := h.top k hk'; rw [h1, mem_singleton] at hk; exact ⟨.inl hk', by rw [h1, hk]⟩
    · have hlt : k < j := by
        by_contra h'; rw [h.not k hk' (by simpa using h')] at hk; simp at hk
      refine ⟨.inr hlt, ?_⟩
      rcases (h.take k hk' hlt).1 with e' | ⟨g', -, e'⟩ <;> rw [e'] at hk ⊢
      · simp at hk
      · rw [mem_singleton.1 hk]
  · exact h.take j hj (by have : (j : ℕ) ≠ i := fun e => hji (Fin.ext e); omega)
include r
theorem start_ok : I.Valid (start D).val.fn := by
  let P₀ : St n m := (tab n fun _ => (pure ∅ : Timed (Finset (Fin m)))).val
  let t₀ : Tab m Bool := (tab m fun _ => pure false).val
  let e₀ : Tab n Bool := (tab n fun _ => pure false).val
  let f1 : St n m × Tab m Bool × Tab n Bool → Fin n → Timed (St n m × Tab m Bool × Tab n Bool) := fun (P, t, e) i => do
    let mi ← isMild D i
    let a ← D.a.get i
    let u ← t.get a
    let f ← op 2 (mi && !u)
    if f then return (← P.set i (← op 1 {a}), ← t.set a true, ← e.set i true) else return (P, t, e)
  have h1 : (fun s : St n m × Tab m Bool × Tab n Bool => Tops I n s.1 s.2.1 s.2.2) (loopT (all n) (P₀, t₀, e₀) f1).val := by
    refine loopT_inv (fun k (s : St n m × Tab m Bool × Tab n Bool) => Tops I k s.1 s.2.1 s.2.2) _ f1 ?_ ?_
    · have h2 : ∀ g, t₀.fn g = false := fun g => by rw [tab_val]; rfl
      have h3 : ∀ g, e₀.fn g = false := fun g => by rw [tab_val]; rfl
      refine ⟨fun g => ?_, fun z hz => ?_, fun z _ => ?_, fun z _ hz => ?_, fun i hi => absurd hi (by omega)⟩
      · dsimp only; rw [h2]; simp [h3]
      · dsimp only at hz; rw [h3] at hz; simp at hz
      · dsimp only; rw [tab_val]; rfl
      · dsimp only at hz; rw [h3] at hz; simp at hz
    · rintro i ⟨P, t, e⟩ h
      dsimp only at h
      have hc : ((isMild D i).val && !(t.get (D.a.get i).val).val) = true ↔ I.Mild i ∧ t.fn (I.a i) ≠ true := by
        rw [and_iff, not_iff, isMild_val r, Tab.get_val, Tab.get_val, r.a]
      have k1 : ((isMild D i).val && !(t.get (D.a.get i).val).val) = true →
          (f1 (P, t, e) i).val = ((P.set i {D.a.fn i}).val, (t.set (D.a.fn i) true).val, (e.set i true).val) := fun h => congrArg Timed.val (if_pos h)
      have k2 : ¬ ((isMild D i).val && !(t.get (D.a.get i).val).val) = true → (f1 (P, t, e) i).val = (P, t, e) := fun h => congrArg Timed.val (if_neg h)
      by_cases h' : ((isMild D i).val && !(t.get (D.a.get i).val).val) = true
      · rw [k1 h']
        rw [hc] at h'
        obtain ⟨h2, h3⟩ := h'
        change Tops I (i + 1) (P.set i {D.a.fn i}).val (t.set (D.a.fn i) true).val (e.set i true).val
        rw [r.a]
        have hei : e.fn i ≠ true := fun h4 => h3 ((h.taken _).2 ⟨i, h4, rfl⟩)
        have hk : ∀ z, (e.set i true).val.fn z = true ↔ z = i ∨ e.fn z = true := fun z => by
          rw [Tab.set_val]
          by_cases hz : z = i
          · subst hz; simp
          · rw [Function.update_of_ne hz]; simp [hz]
        refine ⟨fun g => ?_, fun z hz => ?_, fun z hz => ?_, fun z z' hz hz' he => ?_, fun j hj hm => ?_⟩
        · simp only [hk]
          rw [Tab.set_val]
          by_cases hg : g = I.a i
          · subst hg; rw [Function.update_self]; exact ⟨fun _ => ⟨i, .inl rfl, rfl⟩, fun _ => rfl⟩
          · rw [Function.update_of_ne hg, h.taken]
            exact ⟨fun ⟨z, h4, h5⟩ => ⟨z, .inr h4, h5⟩, fun ⟨z, h4, h5⟩ => h4.elim (fun h6 => absurd (h6 ▸ h5).symm hg) fun h4 => ⟨z, h4, h5⟩⟩
        · rw [Tab.set_val]
          by_cases hzi : z = i
          · subst hzi; rw [Function.update_self]; exact ⟨h2, rfl⟩
          · rw [Function.update_of_ne hzi]; exact h.top z (((hk z).1 hz).resolve_left hzi)
        · have hz := mt (hk z).2 hz; push Not at hz
          rw [Tab.set_val, Function.update_of_ne hz.1]; exact h.not z hz.2
        · have hz := (hk z).1 hz
          have hz' := (hk z').1 hz'
          rcases hz with q1 | q1 <;> rcases hz' with q2 | q2
          · rw [q1, q2]
          · exact absurd ((h.taken _).2 ⟨z', q2, by rw [← he, q1]⟩) h3
          · exact absurd ((h.taken _).2 ⟨z, q1, by rw [he, q2]⟩) h3
          · exact h.one z z' q1 q2 he
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h4 | h4
          · obtain ⟨z, h5, h6⟩ := h.all j h4 hm; exact ⟨z, (hk z).2 (.inr h5), h6⟩
          · obtain rfl := Fin.ext h4; exact ⟨j, (hk j).2 (.inl rfl), rfl⟩
      · rw [k2 h']
        rw [hc] at h'
        refine ⟨h.taken, h.top, h.not, h.one, fun j hj hm => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h4 | h4
        · exact h.all j h4 hm
        · obtain rfl := Fin.ext h4
          exact (h.taken _).1 (by by_contra h5; exact h' ⟨hm, h5⟩)
  obtain ⟨⟨P₁, t₁, e₁⟩, hs⟩ : ∃ s, (loopT (all n) (P₀, t₀, e₀) f1).val = s := ⟨_, rfl⟩
  rw [hs] at h1
  dsimp only at h1
  let f2 : St n m × Tab m Bool → Fin n → Timed (St n m × Tab m Bool) := fun (P, t) i => do
    let (a, b, c, d) ← names D i
    let g ← findT [a, b, c, d] fun g => do op 1 !(← t.get g)
    match (if ← e₁.get i then none else g) with
    | none => return (P, t)
    | some g => return (← P.set i (← op 1 {g}), ← t.set g true)
  have h2 : Rest2 I e₁ n (loopT (all n) (P₁, t₁) f2).val.1 (loopT (all n) (P₁, t₁) f2).val.2 := by
    refine loopT_inv (fun k (s : St n m × Tab m Bool) => Rest2 I e₁ k s.1 s.2) _ f2 ?_ ?_
    · refine ⟨fun g => ?_, fun z hz => (h1.top z hz).2, fun i hi _ => h1.not i hi, fun i _ hi => absurd hi (by omega)⟩
      dsimp only
      rw [h1.taken]
      constructor
      · rintro ⟨z, h2, rfl⟩; exact ⟨z, by rw [(h1.top z h2).2]; exact mem_singleton_self _⟩
      · rintro ⟨z, hz⟩
        by_cases h2 : e₁.fn z = true
        · rw [(h1.top z h2).2, mem_singleton] at hz; exact ⟨z, h2, hz.symm⟩
        · rw [h1.not z h2] at hz; simp at hz
    · rintro i ⟨P, t⟩ h
      dsimp only at h
      simp only [f2]
      rw [Timed.bind_val, names_val r]
      dsimp only
      rw [Timed.bind_val, Timed.bind_val]
      have hp : ∀ g, (do op 1 !(← t.get g) : Timed Bool).val = true ↔ t.fn g ≠ true := fun g => by
        simp only [↓val_bind_iff, ↓op_not, Tab.get_val, ne_eq]
      have hR : ∀ g, g ∈ I.R i ↔ g ∈ [I.a i, I.b i, I.c i, I.d i] := fun g => by simp [Core.R]
      by_cases he : e₁.fn i = true
      · rw [show (e₁.get i).val = true from he]
        exact h.skip fun h' => absurd he h'
      · rw [show (e₁.get i).val = false from Bool.not_eq_true _ |>.mp he]
        cases hf : (findT [I.a i, I.b i, I.c i, I.d i] fun g => do op 1 !(← t.get g)).val with
        | none =>
          refine h.skip fun _ g hg => ?_
          by_contra h'
          exact findT_none.1 hf g ((hR g).1 hg) ((hp g).2 h')
        | some g =>
          have h3 := findT_some hf
          refine h.step he ((hR g).2 h3.1) ((hp g).1 h3.2) fun g' hg' hf' => ?_
          -- the names are in decreasing order
          have hq : ∀ g, (do op 1 !(← t.get g) : Timed Bool).val = !(t.fn g) := fun _ => rfl
          rw [findT_val] at hf
          have o1 := I.hab i; have o2 := I.hbc i; have o3 := I.hcd i
          have hg' := (hR g').1 hg'
          simp only [List.find?_cons, List.find?_nil, hq] at hf
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'
          have hf'' : t.fn g' = false := Bool.not_eq_true _ |>.mp hf'
          cases c1 : t.fn (I.a i) <;> rw [c1] at hf <;> simp only [Bool.not_false, Bool.not_true] at hf
          · obtain rfl := Option.some.inj hf; rcases hg' with rfl | rfl | rfl | rfl <;> omega
          cases c2 : t.fn (I.b i) <;> rw [c2] at hf <;> simp only [Bool.not_false, Bool.not_true] at hf
          · obtain rfl := Option.some.inj hf
            rcases hg' with rfl | rfl | rfl | rfl <;> first | omega | (rw [hf''] at c1; simp at c1)
          cases c3 : t.fn (I.c i) <;> rw [c3] at hf <;> simp only [Bool.not_false, Bool.not_true] at hf
          · obtain rfl := Option.some.inj hf
            rcases hg' with rfl | rfl | rfl | rfl <;> first | omega | (rw [hf''] at c1; simp at c1) | (rw [hf''] at c2; simp at c2)
          cases c4 : t.fn (I.d i) <;> rw [c4] at hf <;> simp only [Bool.not_false, Bool.not_true] at hf
          · obtain rfl := Option.some.inj hf
            rcases hg' with rfl | rfl | rfl | rfl <;> first | omega | (rw [hf''] at c1; simp at c1) | (rw [hf''] at c2; simp at c2) | (rw [hf''] at c3; simp at c3)
          · simp at hf
  have e : (start D).val = (loopT (all n) (P₁, t₁) f2).val.1 := by
    have : (start D).val = (loopT (all n) ((loopT (all n) (P₀, t₀, e₀) f1).val.1, (loopT (all n) (P₀, t₀, e₀) f1).val.2.1) fun (P, t) i => do
        let (a, b, c, d) ← names D i
        let g ← findT [a, b, c, d] fun g => do op 1 !(← t.get g)
        match (if ← (loopT (all n) (P₀, t₀, e₀) f1).val.2.2.get i then none else g) with
        | none => return (P, t)
        | some g => return (← P.set i (← op 1 {g}), ← t.set g true)).val.1 := rfl
    rw [this, hs]
  rw [e]
  refine I.start_valid _ (univ.filter fun z => e₁.fn z = true) (fun i => (i : ℕ)) ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun i hi => ?_, Fin.val_injective, fun i hi => ?_⟩
  · have := (mem_filter.1 hz).2; exact ⟨(h1.top z this).1, h2.top z this⟩
  · exact h1.one z z' (mem_filter.1 hz).2 (mem_filter.1 hz').2 h
  · obtain ⟨z, h3, h4⟩ := h1.all i i.2 hi; exact ⟨z, mem_filter.2 ⟨mem_univ z, h3⟩, h4⟩
  · have := h2.take i (fun h => hi (mem_filter.2 ⟨mem_univ i, h⟩)) i.2
    simpa only [mem_filter, mem_univ, true_and, Fin.lt_def] using this
/-- the program finds an EFX₀ allocation of a reduced instance -/
theorem solveCore_ok (z : Fin n) : EFX0G I.v (solveCore D z).val.fn := by
  have hv := start_ok r
  have hn : (tab n fun _ => (pure none : Timed (Option (Fin n × Finset (Fin m))))).val.fn = fun _ => none := by funext i; rw [tab_val]; rfl
  obtain ⟨X, h1, h2⟩ := rounds_ok r z ((6 * n + 1) * (n + 1) * n) (start D).val (tab n fun _ => (pure none : Timed (Option (Fin n × Finset (Fin m))))).val
    ⟨hv, by rw [hn]; exact Core.fullSys_none _⟩ (by rw [← mul_assoc]; omega)
  unfold solveCore
  rw [Timed.bind_val, Timed.bind_val, Timed.bind_val, Timed.bind_val, Timed.bind_val, op_val, op_val, h1]
  exact h2

end EFX.K4.Run
