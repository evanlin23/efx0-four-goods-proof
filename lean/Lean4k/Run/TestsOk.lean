import Lean4k.Run.Tests
import Lean4k.Run.Values
import Lean4k.Key.Measure
/-! # Section 8: the tests of the program are the definitions -/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
open Core (J nF nL mem_J)
variable {n m : ℕ}

/-- the tables `D` are those of the reduced instance `I` -/
structure Rep (D : Data n m) (I : Core (Fin n) (Fin m)) : Prop where
  v : ∀ i g, (D.v.fn i).fn g = I.v i g
  a : ∀ i, D.a.fn i = I.a i
  b : ∀ i, D.b.fn i = I.b i
  c : ∀ i, D.c.fn i = I.c i
  d : ∀ i, D.d.fn i = I.d i

variable {D : Data n m} {I : Core (Fin n) (Fin m)} (r : Rep D I)
include r
theorem names_val (i : Fin n) : (names D i).val = (I.a i, I.b i, I.c i, I.d i) := by simp [names, r.a, r.b, r.c, r.d]
theorem term_val (i : Fin n) (S : Finset (Fin m)) (g : Fin m) : (term D i S g).val = if g ∈ S then I.v i g else 0 := by simp [term, r.v]
theorem ne (i : Fin n) : I.a i ≠ I.b i ∧ I.a i ≠ I.c i ∧ I.a i ≠ I.d i ∧ I.b i ≠ I.c i ∧ I.b i ≠ I.d i ∧ I.c i ≠ I.d i := by
  have h1 := I.hab i; have h2 := I.hbc i; have h3 := I.hcd i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> have := congrArg (I.v i) e <;> omega
theorem value_val (i : Fin n) (S : Finset (Fin m)) : (value D i S).val = I.val i S := by
  have h1 : I.val i S = ∑ g ∈ I.R i, if g ∈ S then I.v i g else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    exact (sum_subset inter_subset_left fun g h1 h2 => by
      by_contra h'
      exact h2 (mem_inter.2 ⟨h1, (I.pos_iff i g).1 (Nat.pos_of_ne_zero h')⟩)).symm
  obtain ⟨h2, h3, h4, h5, h6, h7⟩ := ne r i
  rw [h1, Core.R, sum_insert (by simp [h2, h3, h4]), sum_insert (by simp [h5, h6]), sum_pair h7]
  simp [value, names_val r, term_val r, add_assoc]
theorem rel_val (i : Fin n) : (rel D i).val = I.R i := by simp [rel, names_val r, Core.R]
theorem setK_val (i : Fin n) : (setK D i).val = I.K i := by simp [setK, r.c, r.d, Core.K]
theorem subs_val (i : Fin n) (T : Finset (Fin m)) : T ∈ (subs D i).val ↔ T ⊆ I.R i := by
  have h := names_val r i
  constructor
  · intro hT
    simp only [subs, h, Timed.bind_val, op_val, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      intro g <;> simp only [Core.R, mem_insert, mem_singleton, notMem_empty] <;> tauto
  · intro hT
    have e : T = (I.R i).filter (· ∈ T) := by rw [filter_mem_eq_inter, inter_eq_right.2 hT]
    simp only [subs, h, Timed.bind_val, op_val]
    rw [e, Core.R, filter_insert, filter_insert, filter_insert, filter_singleton]
    by_cases h1 : I.a i ∈ T <;> by_cases h2 : I.b i ∈ T <;> by_cases h3 : I.c i ∈ T <;> by_cases h4 : I.d i ∈ T <;> simp [h1, h2, h3, h4]
theorem isClaim_val (i : Fin n) (B T : Finset (Fin m)) : (isClaim D i B T).val = true ↔ I.Claim i B T := by
  simp only [isClaim, Timed.bind_val, op_val, names_val r, rel_val r, value_val r, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, fun T' hT' => ?_⟩
    obtain ⟨g, hg, hg'⟩ := exists_of_ssubset hT'
    have : I.val i T' ≤ I.val i (T.erase g) := sum_le_sum_of_subset fun x hx => mem_erase.2 ⟨fun e => hg' (e ▸ hx), hT'.1 hx⟩
    refine this.trans ?_
    have hR := (mem_sdiff.1 (h1 hg)).1
    simp only [Core.R, mem_insert, mem_singleton] at hR
    rcases hR with rfl | rfl | rfl | rfl
    exacts [h3 hg, h4 hg, h5 hg, h6 hg]
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun h => h3 _ (erase_ssubset h), fun h => h3 _ (erase_ssubset h), fun h => h3 _ (erase_ssubset h), fun h => h3 _ (erase_ssubset h)⟩
theorem isSafe_val (i : Fin n) (B : Finset (Fin m)) : (isSafe D i B).val = true ↔ I.Safe i B := by
  simp [isSafe, rel_val r, value_val r, Core.Safe]
theorem four_val (i : Fin n) : (four D i).val = (I.v i (I.a i), I.v i (I.b i), I.v i (I.c i), I.v i (I.d i)) := by
  simp [four, names_val r, term_val r]
theorem isMild_val (i : Fin n) : (isMild D i).val = true ↔ I.Mild i := by simp [isMild, four_val r, Core.Mild]
theorem isMid_val (i : Fin n) (B : Finset (Fin m)) : (isMid D i B).val = true ↔ I.MidPair i B := by
  simp only [isMid, Timed.bind_val, op_val, names_val r, rel_val r, value_val r, four_val r, isSafe_val r, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff, Core.MidPair]
open Classical in
theorem rate_val (i : Fin n) (B : Finset (Fin m)) : (rate D i B).val = if I.Hold i B then some (I.score i B) else none := by
  have hK : I.K i = {I.c i, I.d i} := rfl
  simp only [rate, Timed.bind_val, op_val, names_val r, rel_val r, isSafe_val r, isMid_val r, isMild_val r, Core.score, ← hK]
  have hR : ∀ g, g ∈ I.R i ↔ g = I.a i ∨ g = I.b i ∨ g = I.c i ∨ g = I.d i := fun g => by simp [Core.R]
  by_cases h1 : B ⊆ I.R i ∧ I.Safe i B
  · have : I.Hold i B := .inr (.inr (.inr (.inr h1)))
    simp [h1, this]
  by_cases h2 : I.MidPair i B
  · have : I.Hold i B := .inr (.inr (.inr (.inl h2)))
    simp [h1, h2, this]
  by_cases h3 : B = {I.a i}
  · have : I.Hold i B := .inr (.inl ⟨_, (hR _).2 (.inl rfl), h3⟩)
    simp only [if_neg h1, if_neg h2, if_pos h3, if_pos this]
  by_cases h4 : B = {I.b i} ∨ (I.Mild i ∧ B = I.K i)
  · have : I.Hold i B := h4.elim (fun h => .inr (.inl ⟨_, (hR _).2 (.inr (.inl rfl)), h⟩)) fun h => .inr (.inr (.inl h))
    simp only [if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_pos this]
  by_cases h5 : B = {I.c i}
  · have : I.Hold i B := .inr (.inl ⟨_, (hR _).2 (.inr (.inr (.inl rfl))), h5⟩)
    simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_pos this]
  by_cases h6 : B = {I.d i}
  · have : I.Hold i B := .inr (.inl ⟨_, (hR _).2 (.inr (.inr (.inr rfl))), h6⟩)
    simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_pos h6, if_pos this]
  simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
  by_cases h7 : B = ∅
  · have : I.Hold i B := .inl h7
    simp only [if_pos h7, if_pos this]
  · rw [if_neg h7, if_neg]
    rintro (h | ⟨g, hg, h⟩ | h | h | h)
    · exact h7 h
    · rcases (hR g).1 hg with rfl | rfl | rfl | rfl
      exacts [h3 h, h4 (.inl h), h5 h, h6 h]
    exacts [h4 (.inr h), h2 h, h1 h]
theorem rate_some (i : Fin n) (B : Finset (Fin m)) : (rate D i B).val.isSome = true ↔ I.Hold i B := by
  rw [rate_val r]; split_ifs with h <;> simp [h]
theorem rate_get {i : Fin n} {B : Finset (Fin m)} (h : I.Hold i B) : (rate D i B).val.getD 0 = I.score i B := by rw [rate_val r, if_pos h]; rfl

/-! ### States -/

variable (P : St n m)
theorem claims_val (j : Fin n) (T : Finset (Fin m)) : (claims D P j T).val = true ↔ I.Claim j (P j) T := by simp [claims, isClaim_val r]
theorem anyClaim_val (i : Fin n) (q : Fin n → Finset (Fin m) → Timed Bool) :
    (anyClaim D P i q).val = true ↔ ∃ j T, j ≠ i ∧ I.Claim j (P j) T ∧ (q j T).val = true := by
  simp only [anyClaim, ↓anyT_val, List.mem_finRange, true_and, Timed.bind_val, op_val, Bool.and_eq_true, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff, claims_val r, subs_val r]
  constructor
  · rintro ⟨j, T, -, ⟨h1, h2⟩, h3⟩; exact ⟨j, T, h1, h2, h3⟩
  · rintro ⟨j, T, h1, h2, h3⟩; exact ⟨j, T, h2.1.trans sdiff_subset, ⟨h1, h2⟩, h3⟩
theorem isClean_val (i : Fin n) (S : Finset (Fin m)) : (isClean D P i S).val = true ↔ I.Clean P i S := by
  simp only [isClean, Timed.bind_val, op_val, Bool.not_eq_true', ← Bool.not_eq_true, anyClaim_val r, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff, Core.Clean]
  constructor
  · intro h j T h1 h2 h3; exact h ⟨j, T, h1, h2, h3⟩
  · rintro h ⟨j, T, h1, h2, h3⟩; exact h j T h1 h2 h3
theorem isWanted_val (g : Fin m) : (isWanted D P g).val = true ↔ I.Wanted P g := by simp [isWanted, claims_val r, Core.Wanted]
theorem isFrozen_val (hP : I.IsState P) (i : Fin n) : (isFrozen D P i).val = true ↔ I.Frozen P i := by
  unfold isFrozen; rw [val_bind_iff, names_val r]
  simp only [↓val_bind_iff, ↓op_dec, ↓op_and, ↓dec_iff, ↓anyT_val, Timed.bind_val, op_val, Tab.get_val, isWanted_val r]
  constructor
  · rintro ⟨g, -, h1, h2⟩; exact ⟨g, h1, h2⟩
  · rintro ⟨g, h1, h2⟩
    have : g ∈ I.R i := (hP.hold i).sub (by rw [h1]; exact mem_singleton_self g)
    exact ⟨g, by simpa [Core.R] using this, h1, h2⟩
theorem isLow_val (hP : I.IsState P) (i : Fin n) : (isLow D P i).val = true ↔ I.Low P i := by
  simp only [isLow, Timed.bind_val, op_val, Tab.get_val, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff, isMild_val r, rate_get r (hP.hold i), Core.Low]
theorem isLazy_val (i : Fin n) : (isLazy D P i).val = true ↔ I.Lazy P i := by simp [isLazy, isMild_val r, setK_val r, Core.Lazy]
theorem isLeader_val (hP : I.IsState P) (i : Fin n) : (isLeader D P i).val = true ↔ I.Leader P i := by
  refine Iff.trans (b := I.Mild i ∧ P i = {I.a i} ∧ ∃ j, I.Low P j ∧ I.a j = I.a i) ?_ Iff.rfl
  refine decide_eq_true_iff.trans (and_congr (isMild_val r i) (and_congr (by simp [r.a]) ?_))
  simp only [↓val_bind_iff, ↓op_dec, ↓op_and, ↓dec_iff, ↓anyT_val, List.mem_finRange, true_and, Timed.bind_val, op_val, Tab.get_val, isLow_val r P hP, r.a]
omit r in
theorem isLeft_val (g : Fin m) : (isLeft P g).val = true ↔ g ∈ J P.fn := by simp [isLeft, Core.J, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff]
theorem isMiddle_val (i : Fin n) : (isMid D i (P i)).val = true ↔ I.Middle P i := isMid_val r i _
theorem isValid_val : (isValid D P).val = true ↔ I.Valid P := by
  constructor
  · intro h
    simp only [isValid, Timed.bind_val, op_val, Bool.and_eq_true, ↓allT_val, List.mem_finRange, true_imp_iff, Tab.get_val, rate_some r, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hP : I.IsState P := ⟨h1, h2⟩
    refine ⟨hP, ?_, fun i => (isClean_val r P i _).1 (h4 i), ?_⟩
    · rintro g ⟨i, hi⟩
      have hg : g ∈ I.R i := (mem_sdiff.1 (hi.1 (mem_singleton_self g))).1
      have := h3 i g (by simpa [names_val r, Core.R] using hg)
      rw [claims_val r] at this
      simpa [hi, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff] using this
    · intro i hi
      have := h5 i
      rw [isLow_val r P hP] at this
      simpa [hi, isMild_val r, r.a, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff] using this
  · intro h
    have hP := h.toIsState
    simp only [isValid, Timed.bind_val, op_val, Bool.and_eq_true, ↓allT_val, List.mem_finRange, true_imp_iff, Tab.get_val, rate_some r, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff]
    refine ⟨⟨⟨⟨hP.hold, hP.disj⟩, fun i g _ => ?_⟩, fun i => (isClean_val r P i _).2 (h.v2 i)⟩, fun i => ?_⟩
    · rw [claims_val r]
      by_cases hc : I.Claim i (P i) {g}
      · refine .inr ?_; simpa [↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff] using h.v1 g ⟨i, hc⟩
      · exact .inl hc
    · rw [isLow_val r P hP]
      by_cases hc : I.Low P i
      · refine .inr ?_; simpa [isMild_val r, r.a, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff] using h.v3 i hc
      · exact .inl hc
/-- the conditions of Definition 6.1 for one full agent -/
theorem isFull_val (hP : I.IsState P) (F : Fu n m) (i x : Fin n) (T : Finset (Fin m)) : (isFull D P F i x T).val = true ↔
    (I.Lazy P i ∨ I.Middle P i) ∧ x ≠ i ∧ I.Claim x (P x) T ∧ (T = P i ∨ ∃ e ∈ J P.fn, T = insert e (P i)) ∧ I.Clean P i T ∧
      (∀ j x' T', i ≠ j → F j = some (x', T') → Disjoint T T') ∧ (I.Lazy P i → T.card = 3) ∧
      (I.Middle P i → ¬ I.Leader P x ∧ (I.Middle P x → (F x).isSome)) := by
  have hd : ∀ j, (match F.fn j with
      | none => op 1 true
      | some (_, T') => op 3 (decide (i ≠ j → Disjoint T T'))).val = true ↔ ∀ x' T', i ≠ j → F j = some (x', T') → Disjoint T T' := fun j => by
    cases h : F.fn j with
    | none => simp
    | some p => simp only [op_val, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff, Option.some.injEq]
                exact ⟨fun h1 x' T' h2 h3 => by rw [h3] at h1; exact h1 h2, fun h1 h2 => h1 p.1 p.2 h2 rfl⟩
  have ho : (P i ⊆ T ∧ (T \ P i).card ≤ 1 ∧ ∀ j, Disjoint (T \ P i) (P j)) ↔ (T = P i ∨ ∃ e ∈ J P.fn, T = insert e (P i)) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with h | h
      · exact .inl (subset_antisymm (sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 h)) h1)
      · obtain ⟨e, he⟩ := card_eq_one.1 h
        refine .inr ⟨e, (mem_J e).2 fun j hj => disjoint_left.1 (h3 j) (by rw [he]; exact mem_singleton_self e) hj, ?_⟩
        rw [← sdiff_union_of_subset h1, he]; rfl
    · rintro (rfl | ⟨e, he, rfl⟩)
      · simp
      · refine ⟨subset_insert _ _, ?_, fun j => disjoint_left.2 fun g h1 h2 => ?_⟩
        · refine le_trans (card_le_card (t := {e}) fun g hg => ?_) (by simp)
          rw [mem_sdiff, mem_insert] at hg; simp; tauto
        · rw [mem_sdiff, mem_insert] at h1
          rcases h1.1 with rfl | h'
          exacts [(mem_J g).1 he j h2, h1.2 h']
  refine decide_eq_true_iff.trans ?_
  simp only [↓allT_val, ↓val_bind_iff, ↓op_dec, List.mem_finRange, true_imp_iff, Timed.bind_val, op_val, Tab.get_val, isLazy_val r, isMid_val r, claims_val r, isClean_val r, isLeader_val r P hP, hd]
  rw [← ho]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩; exact ⟨h1, h2, h3, ⟨h4, h5, h6⟩, h7, fun j x' T' => (hd j).1 (h8 j) x' T', h9, h10⟩
  · rintro ⟨h1, h2, h3, ⟨h4, h5, h6⟩, h7, h8, h9, h10⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, fun j => (hd j).2 fun x' T' => h8 j x' T', h9, h10⟩
theorem isFullSys_val (hP : I.IsState P) (F : Fu n m) : (isFullSys D P F).val = true ↔ I.FullSys P F := by
  have : (isFullSys D P F).val = true ↔ ∀ i x T, F i = some (x, T) → (isFull D P F i x T).val = true := by
    simp only [isFullSys, ↓allT_val, List.mem_finRange, true_imp_iff, Timed.bind_val, Tab.get_val]
    refine forall_congr' fun i => ?_
    cases h : F.fn i with
    | none => simp
    | some p => exact ⟨fun h1 x T h2 => by obtain rfl := Option.some.inj h2; exact h1, fun h1 => h1 _ _ rfl⟩
  rw [this]
  simp only [isFull_val r P hP]
  constructor
  · intro h
    exact ⟨fun i x T e => (h i x T e).1, fun i x T e => (h i x T e).2.1, fun i x T e => (h i x T e).2.2.1, fun i x T e => (h i x T e).2.2.2.1,
      fun i x T e => (h i x T e).2.2.2.2.1, fun i j x x' T T' hij e e' => (h i x T e).2.2.2.2.2.1 j x' T' hij e',
      fun i x T e => (h i x T e).2.2.2.2.2.2.1, fun i x T e => (h i x T e).2.2.2.2.2.2.2⟩
  · intro h i x T e
    exact ⟨h.kind i x T e, h.ne i x T e, h.claim i x T e, h.offer i x T e, h.clean i x T e, fun j x' T' hij e' => h.disj i j x x' T T' hij e e',
      h.lazy i x T e, h.middle i x T e⟩
theorem measure_val (hP : I.IsState P) (F : Fu n m) : (measure D P F).val = (I.tot P, nF F.fn, I.nL P) := by
  classical
  have h1 : ∀ i, ((rate D i (P i)).val.getD 0) = I.score i (P i) := fun i => rate_get r (hP.hold i)
  simp only [measure, Timed.bind_val, Timed.pure_val, op_val, sumT_fin, Tab.get_val, h1, Core.tot, nF, Core.nL, isLazy_val r, card_filter]
  congr 3
/-- what `check` gives -/
theorem check_some {F : Fu n m} (hP : I.IsState P) {μ : ℕ × ℕ × ℕ} (hμ : μ = (measure D P F).val) {P' : St n m} {F' : Fu n m} {C : St n m × Fu n m}
    (h : (check D μ P' F').val = some C) : C = (P', F') ∧ I.Good (P'.fn, F'.fn) ∧ I.MeasLt (P.fn, F.fn) (P'.fn, F'.fn) := by
  simp only [check, Timed.bind_val, op_val] at h
  split_ifs at h with h'
  obtain ⟨h1, h2, h3⟩ := h'
  rw [isValid_val r] at h1
  rw [isFullSys_val r P' h1.toIsState] at h2
  rw [measure_val r P' h1.toIsState, hμ, measure_val r P hP] at h3
  exact ⟨(Option.some.inj h).symm, ⟨h1, h2⟩, h3⟩
theorem check_none {F : Fu n m} (hP : I.IsState P) {μ : ℕ × ℕ × ℕ} (hμ : μ = (measure D P F).val) {P' : St n m} {F' : Fu n m}
    (h : (check D μ P' F').val = none) (hG : I.Good (P'.fn, F'.fn)) : ¬ I.MeasLt (P.fn, F.fn) (P'.fn, F'.fn) := fun h3 => by
  simp only [check, Timed.bind_val, op_val] at h
  rw [if_pos ⟨(isValid_val r P').2 hG.1, (isFullSys_val r P' hG.1.toIsState F').2 hG.2, by rw [measure_val r P' hG.1.toIsState, hμ, measure_val r P hP]; exact h3⟩] at h
  simp at h
open Classical in
theorem finish_val (X : Tab m (Fin n)) : (finish D P X).val = if I.IsFinish P X.fn then some X else none := by
  simp only [finish, Timed.bind_val, op_val]
  refine if_congr ?_ rfl rfl
  have hk : ∀ i, (sumT (all m) fun g => do op 2 (if (← X.get g) = i then 1 else 0)).val = (univ.filter fun g => X.fn g = i).card := fun i => by
    rw [sumT_fin, card_filter]; rfl
  have hin : ∀ i j T, I.Claim j (P j) T → ((∀ g ∈ [D.a.fn j, D.b.fn j, D.c.fn j, D.d.fn j], g ∈ T → X.fn g = i) ∧ T.card < (univ.filter fun g => X.fn g = i).card ↔
      T ⊂ (univ.filter fun g => X.fn g = i)) := fun i j T hT => by
    constructor
    · rintro ⟨h1, h2⟩
      refine ssubset_of_subset_of_ne (fun g hg => mem_filter.2 ⟨mem_univ g, h1 g ?_ hg⟩) fun e => by rw [← e] at h2; omega
      have := (mem_sdiff.1 (hT.1 hg)).1
      simpa [Core.R, r.a, r.b, r.c, r.d] using this
    · intro h; exact ⟨fun g _ hg => (mem_filter.1 (h.1 hg)).2, card_lt_card h⟩
  refine and_congr ?_ ?_
  · simp only [↓allT_val, List.mem_finRange, true_imp_iff, Timed.bind_val, op_val, Tab.get_val, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff]
    exact forall_comm
  · simp only [↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff, ↓allT_val, List.mem_finRange, true_imp_iff, Timed.bind_val, op_val, Tab.get_val, tab_val, hk]
    refine forall_congr' fun i => ?_
    rw [anyClaim_val r]
    simp only [Timed.bind_val, op_val, Bool.and_eq_true, ↓val_bind_iff, ↓op_dec, ↓op_and, ↓op_or, ↓op_not, ↓and_iff, ↓not_iff, ↓dec_iff, ↓allT_val, names, Tab.get_val, Timed.pure_val, Core.Clean]
    constructor
    · intro h j T h1 h2 h3; exact h ⟨j, T, h1, h2, (hin i j T h2).2 h3⟩
    · rintro h ⟨j, T, h1, h2, h3⟩; exact h j T h1 h2 ((hin i j T h2).1 h3)

end EFX.K4.Run
