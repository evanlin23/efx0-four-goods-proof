import Lean4k.Run.StartOk
import Lean4k.Reduction.Reduce
/-! # Section 8: the reduction of the program (Lemma 3.1), and the allocation that it finds -/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
variable {n m : ℕ}

theorem best_ok (w : Tab m ℕ) (S : Finset (Fin m)) (z : Fin m) (hS : S.card < m) :
    (best w S z).val ∉ S ∧ ∀ h, h ∉ S → w.fn h ≤ w.fn (best w S z).val := by
  let f : Option (Fin m × ℕ) → Fin m → Timed (Option (Fin m × ℕ)) := fun r g => do
    let x ← w.get g
    op 4 (if g ∉ S ∧ (∀ p ∈ r, p.2 < x) then some (g, x) else r)
  have := loopT_inv (fun k (r : Option (Fin m × ℕ)) => (∀ p, r = some p → p.1 ∉ S ∧ p.2 = w.fn p.1 ∧ ∀ h : Fin m, (h : ℕ) < k → h ∉ S → w.fn h ≤ p.2) ∧
      (r = none → ∀ h : Fin m, (h : ℕ) < k → h ∈ S)) none f ⟨fun p hp => by simp at hp, fun _ h hh => absurd hh (by omega)⟩ (by
    rintro g r ⟨h1, h2⟩
    simp only [f, Timed.bind_val, op_val]
    split_ifs with h
    · obtain ⟨h3, h4⟩ := h
      refine ⟨fun p hp => ?_, fun hp => by simp at hp⟩
      obtain rfl := Option.some.inj hp
      refine ⟨h3, rfl, fun h hh hS => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hh with h5 | h5
      · cases r with
        | none => exact absurd (h2 rfl h h5) hS
        | some p => exact ((h1 p rfl).2.2 h h5 hS).trans (h4 p rfl).le
      · obtain rfl := Fin.ext h5; exact le_rfl
    · refine ⟨fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.1, fun h' hh hS => ?_⟩, fun hp h' hh => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with h5 | h5
        · exact (h1 p hp).2.2 h' h5 hS
        · obtain rfl := Fin.ext h5
          by_contra hlt
          exact h ⟨hS, fun p' hp' => by rw [hp] at hp'; obtain rfl := Option.some.inj hp'; exact not_le.1 hlt⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with h5 | h5
        · exact h2 hp h' h5
        · obtain rfl := Fin.ext h5
          by_contra hS
          exact h ⟨hS, fun p' hp' => by rw [hp] at hp'; simp at hp'⟩)
  have e : (best w S z).val = (((loopT (all m) none f).val.map Prod.fst).getD z) := rfl
  rw [e]
  cases h : (loopT (all m) none f).val with
  | none =>
    have h1 := card_le_card (fun g _ => this.2 h g g.2 : (univ : Finset (Fin m)) ⊆ S)
    rw [card_univ, Fintype.card_fin] at h1; omega
  | some p =>
    obtain ⟨h1, h2, h3⟩ := this.1 p h
    exact ⟨h1, fun g hg => (h3 g g.2 hg).trans h2.le⟩

/-- a sum over a set that contains at most the four different goods `a, b, c, d` -/
theorem sum_four {a b c d : Fin m} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) (f : Fin m → ℕ)
    (hf : ∀ g, g ≠ a → g ≠ b → g ≠ c → g ≠ d → f g = 0) (S : Finset (Fin m)) :
    ∑ g ∈ S, f g = (if a ∈ S then f a else 0) + (if b ∈ S then f b else 0) + (if c ∈ S then f c else 0) + (if d ∈ S then f d else 0) := by
  have e : ∑ g ∈ S, f g = ∑ g ∈ ({a, b, c, d} : Finset (Fin m)), if g ∈ S then f g else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm]
    refine (sum_subset inter_subset_left fun g k1 k2 => hf g ?_ ?_ ?_ ?_).symm <;> intro e <;> exact k2 (mem_inter.2 ⟨k1, by simp [e]⟩)
  rw [e, sum_insert (by simp [h1, h2, h3]), sum_insert (by simp [h4, h5]), sum_pair h6]; ring

/-- **the values after the reduction**: with four more goods and the new values the instance is reduced, and an EFX₀ allocation gives one for the old
values -/
theorem pad_ok (v : Tab n (Tab m ℕ)) (h4 : AtMost4 fun i g => (v.fn i).fn g) (hc : ∀ i, Balanced (fun i g => (v.fn i).fn g) i) :
    ∃ I : Core (Fin n) (Fin (m + 4)), Rep (pad v).val I ∧
      ∀ X : Fin (m + 4) → Fin n, EFX0G I.v X → EFX0G (fun i g => (v.fn i).fn g) fun g => X (Fin.castAdd 4 g) := by
  let w : Fin n → Fin (m + 4) → ℕ := fun i g => if h : g.1 < m then (v.fn i).fn ⟨g.1, h⟩ else 0
  have hw1 : ∀ i (g : Fin m), w i (Fin.castAdd 4 g) = (v.fn i).fn g := fun i g => dif_pos g.2
  have hw2 : ∀ i (g : Fin 4), w i (Fin.natAdd m g) = 0 := fun i g => dif_neg (by simp)
  let W : Tab n (Tab (m + 4) ℕ) := (tab n fun i => do
    let r ← v.get i
    tab (m + 4) fun g => if h : g.1 < m then do op 1 (← r.get ⟨g.1, h⟩) else op 1 0).val
  have hW : ∀ i g, (W.fn i).fn g = w i g := fun i g => by
    rw [tab_val, Timed.bind_val, tab_val, Tab.get_val]
    simp only [w]; split_ifs <;> rfl
  let z : Fin (m + 4) := ⟨m, by omega⟩
  let A : Tab n (Fin (m + 4)) := (tab n fun i => do best (← W.get i) ∅ z).val
  let B : Tab n (Fin (m + 4)) := (tab n fun i => do best (← W.get i) (← op 1 {← A.get i}) z).val
  let C : Tab n (Fin (m + 4)) := (tab n fun i => do best (← W.get i) (← op 2 {← A.get i, ← B.get i}) z).val
  let E : Tab n (Fin (m + 4)) := (tab n fun i => do best (← W.get i) (← op 3 {← A.get i, ← B.get i, ← C.get i}) z).val
  have hA : ∀ i, ∀ h, w i h ≤ w i (A.fn i) := fun i h => by
    have := best_ok (W.fn i) ∅ z (by simp)
    rw [← hW, ← hW, show A.fn i = (best (W.fn i) ∅ z).val by rw [tab_val]; rfl]
    exact this.2 h (notMem_empty h)
  have hB : ∀ i, B.fn i ≠ A.fn i ∧ ∀ h, h ≠ A.fn i → w i h ≤ w i (B.fn i) := fun i => by
    have := best_ok (W.fn i) {A.fn i} z (by simp)
    rw [show B.fn i = (best (W.fn i) {A.fn i} z).val by rw [tab_val]; rfl]
    refine ⟨fun e => this.1 (mem_singleton.2 e), fun h hh => ?_⟩
    rw [← hW, ← hW]; exact this.2 h (by simpa using hh)
  have hC : ∀ i, (C.fn i ≠ A.fn i ∧ C.fn i ≠ B.fn i) ∧ ∀ h, h ≠ A.fn i → h ≠ B.fn i → w i h ≤ w i (C.fn i) := fun i => by
    have := best_ok (W.fn i) {A.fn i, B.fn i} z (lt_of_le_of_lt card_le_two (by omega))
    rw [show C.fn i = (best (W.fn i) {A.fn i, B.fn i} z).val by rw [tab_val]; rfl]
    refine ⟨by simpa using this.1, fun h h1 h2 => ?_⟩
    rw [← hW, ← hW]; exact this.2 h (by simp [h1, h2])
  have hE : ∀ i, (E.fn i ≠ A.fn i ∧ E.fn i ≠ B.fn i ∧ E.fn i ≠ C.fn i) ∧ ∀ h, h ≠ A.fn i → h ≠ B.fn i → h ≠ C.fn i → w i h ≤ w i (E.fn i) := fun i => by
    have := best_ok (W.fn i) {A.fn i, B.fn i, C.fn i} z (lt_of_le_of_lt card_le_three (by omega))
    rw [show E.fn i = (best (W.fn i) {A.fn i, B.fn i, C.fn i} z).val by rw [tab_val]; rfl]
    refine ⟨by simpa using this.1, fun h h1 h2 h3 => ?_⟩
    rw [← hW, ← hW]; exact this.2 h (by simp [h1, h2, h3])
  -- all other goods are worth nothing
  have h0 : ∀ i g, g ≠ A.fn i → g ≠ B.fn i → g ≠ C.fn i → g ≠ E.fn i → w i g = 0 := fun i g h1 h2 h3 h5 => by
    by_contra hg
    have hle : (univ.filter fun g => 0 < w i g).card ≤ 4 := by
      refine le_trans ((card_le_card (t := (univ.filter fun g => 0 < (v.fn i).fn g).image (Fin.castAdd 4)) fun g hg => ?_).trans card_image_le) (h4 i)
      have := (mem_filter.1 hg).2
      by_cases hlt : g.1 < m
      · exact mem_image.2 ⟨⟨g.1, hlt⟩, mem_filter.2 ⟨mem_univ _, by rw [← hw1]; exact this⟩, Fin.ext rfl⟩
      · rw [show w i g = 0 from dif_neg hlt] at this; exact absurd this (lt_irrefl 0)
    have hsub : ({g, A.fn i, B.fn i, C.fn i, E.fn i} : Finset (Fin (m + 4))) ⊆ univ.filter fun g => 0 < w i g := by
      have k0 := Nat.pos_of_ne_zero hg
      have k1 := hA i g; have k2 := (hB i).2 g h1; have k3 := (hC i).2 g h1 h2; have k4 := (hE i).2 g h1 h2 h3
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      refine mem_filter.2 ⟨mem_univ x, ?_⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [h1, h2, h3, h5]), card_insert_of_notMem (by simp [(hB i).1.symm, (hC i).1.1.symm, (hE i).1.1.symm]),
      card_insert_of_notMem (by simp [(hC i).1.2.symm, (hE i).1.2.1.symm]), card_pair (hE i).1.2.2.symm] at this
    omega
  let u : Fin n → Fin (m + 4) → ℕ := fun i g => if g = A.fn i then 16 * w i g + 8 else if g = B.fn i then 16 * w i g + 4 else
    if g = C.fn i then 16 * w i g + 2 else if g = E.fn i then 16 * w i g + 1 else 0
  have ua : ∀ i, u i (A.fn i) = 16 * w i (A.fn i) + 8 := fun i => if_pos rfl
  have ub : ∀ i, u i (B.fn i) = 16 * w i (B.fn i) + 4 := fun i => by simp only [u, if_neg (hB i).1, if_true]
  have uc : ∀ i, u i (C.fn i) = 16 * w i (C.fn i) + 2 := fun i => by simp only [u, if_neg (hC i).1.1, if_neg (hC i).1.2, if_true]
  have ud : ∀ i, u i (E.fn i) = 16 * w i (E.fn i) + 1 := fun i => by simp only [u, if_neg (hE i).1.1, if_neg (hE i).1.2.1, if_neg (hE i).1.2.2, if_true]
  have u0 : ∀ i g, g ≠ A.fn i → g ≠ B.fn i → g ≠ C.fn i → g ≠ E.fn i → u i g = 0 := fun i g h1 h2 h3 h5 => by
    simp only [u, if_neg h1, if_neg h2, if_neg h3, if_neg h5]
  have hsu := fun i => sum_four (hB i).1.symm (hC i).1.1.symm (hE i).1.1.symm (hC i).1.2.symm (hE i).1.2.1.symm (hE i).1.2.2.symm (u i) (u0 i)
  have hsw := fun i => sum_four (hB i).1.symm (hC i).1.1.symm (hE i).1.1.symm (hC i).1.2.symm (hE i).1.2.1.symm (hE i).1.2.2.symm (w i) (h0 i)
  have hord : ∀ i (S T : Finset (Fin (m + 4))), ∑ g ∈ S, w i g < ∑ g ∈ T, w i g → ∑ g ∈ S, u i g < ∑ g ∈ T, u i g := fun i S T h => by
    rw [hsw, hsw] at h
    rw [hsu, hsu, ua, ub, uc, ud]
    split_ifs at h ⊢ <;> omega
  have hsum : ∀ i, ∑ g, w i g = ∑ g, (v.fn i).fn g := fun i => by
    rw [Fin.sum_univ_add]; simp only [hw1, hw2]; simp
  have hbal : ∀ i, w i (A.fn i) < w i (B.fn i) + w i (C.fn i) + w i (E.fn i) := fun i => by
    have h1 := hsw i univ
    simp only [mem_univ, if_true] at h1
    obtain ⟨g, hg⟩ := (hc i).1
    have h2 := hA i (Fin.castAdd 4 g)
    rw [hw1] at h2
    have hlt : (A.fn i).1 < m := by
      by_contra h'
      have : w i (A.fn i) = 0 := dif_neg h'
      dsimp only at hg; omega
    have h3 : w i (A.fn i) = (v.fn i).fn ⟨_, hlt⟩ := dif_pos hlt
    have h5 := (hc i).2 ⟨_, hlt⟩ (by dsimp only at hg ⊢; omega)
    have h6 := add_sum_erase univ (fun g => (v.fn i).fn g) (mem_univ (⟨_, hlt⟩ : Fin m))
    dsimp only at h5 h6
    rw [← hsum] at h6; omega
  refine ⟨⟨u, A.fn, B.fn, C.fn, E.fn, fun i g => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i S T hS hT e => ?_⟩, ⟨fun i g => ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    fun X hX i j hij h hh => ?_⟩
  · constructor
    · intro h
      by_contra h'
      push Not at h'
      rw [u0 i g h'.1 h'.2.1 h'.2.2.1 h'.2.2.2] at h; omega
    · rintro (rfl | rfl | rfl | rfl)
      · rw [ua]; omega
      · rw [ub]; omega
      · rw [uc]; omega
      · rw [ud]; omega
  · rw [ua, ub]; have := hA i (B.fn i); omega
  · rw [ub, uc]; have := (hB i).2 (C.fn i) (hC i).1.1; omega
  · rw [uc, ud]; have := (hC i).2 (E.fn i) (hE i).1.1 (hE i).1.2.1; omega
  · rw [ua, ub, uc, ud]; have := hbal i; omega
  · rw [hsu, hsu, ua, ub, uc, ud] at e
    have hs : ∀ (c : Prop) [Decidable c] (p k : ℕ), (if c then 16 * p + k else 0) = 16 * (if c then p else 0) + k * (if c then 1 else 0) := fun c _ p k => by
      split_ifs <;> omega
    have hb : ∀ (c : Prop) [Decidable c], (if c then 1 else 0) ≤ 1 := fun c _ => by split_ifs <;> omega
    have hq : ∀ (c c' : Prop) [Decidable c] [Decidable c'], (if c then 1 else 0) = (if c' then 1 else 0) → (c ↔ c') := fun c c' _ _ h => by
      by_cases h1 : c <;> by_cases h2 : c' <;> simp [h1, h2] at h ⊢
    simp only [hs] at e
    have k : (A.fn i ∈ S ↔ A.fn i ∈ T) ∧ (B.fn i ∈ S ↔ B.fn i ∈ T) ∧ (C.fn i ∈ S ↔ C.fn i ∈ T) ∧ (E.fn i ∈ S ↔ E.fn i ∈ T) := by
      have a1 := hb (A.fn i ∈ S); have a2 := hb (B.fn i ∈ S); have a3 := hb (C.fn i ∈ S); have a4 := hb (E.fn i ∈ S)
      have b1 := hb (A.fn i ∈ T); have b2 := hb (B.fn i ∈ T); have b3 := hb (C.fn i ∈ T); have b4 := hb (E.fn i ∈ T)
      have : (if A.fn i ∈ S then 1 else 0) = (if A.fn i ∈ T then 1 else 0) ∧ (if B.fn i ∈ S then 1 else 0) = (if B.fn i ∈ T then 1 else 0) ∧
          (if C.fn i ∈ S then 1 else 0) = (if C.fn i ∈ T then 1 else 0) ∧ (if E.fn i ∈ S then 1 else 0) = (if E.fn i ∈ T then 1 else 0) := by
        clear hs hb hq hsu hsw hord hbal hsum h0
        generalize (if A.fn i ∈ S then 1 else 0) = x1 at *; generalize (if B.fn i ∈ S then 1 else 0) = x2 at *
        generalize (if C.fn i ∈ S then 1 else 0) = x3 at *; generalize (if E.fn i ∈ S then 1 else 0) = x4 at *
        generalize (if A.fn i ∈ T then 1 else 0) = y1 at *; generalize (if B.fn i ∈ T then 1 else 0) = y2 at *
        generalize (if C.fn i ∈ T then 1 else 0) = y3 at *; generalize (if E.fn i ∈ T then 1 else 0) = y4 at *
        omega
      exact ⟨hq _ _ this.1, hq _ _ this.2.1, hq _ _ this.2.2.1, hq _ _ this.2.2.2⟩
    ext g
    constructor
    · intro hg
      have := hS hg
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl
      exacts [k.1.1 hg, k.2.1.1 hg, k.2.2.1.1 hg, k.2.2.2.1 hg]
    · intro hg
      have := hT hg
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl
      exacts [k.1.2 hg, k.2.1.2 hg, k.2.2.1.2 hg, k.2.2.2.2 hg]
  · change Tab.fn ((tab n (_ : Fin n → Timed (Tab (m + 4) ℕ))).val.fn i) g = u i g
    rw [tab_val]
    refine (tab_val _ _ _).trans ?_
    change (if g = A.fn i then 16 * (W.fn i).fn g + 8 else if g = B.fn i then 16 * (W.fn i).fn g + 4 else
      if g = C.fn i then 16 * (W.fn i).fn g + 2 else if g = E.fn i then 16 * (W.fn i).fn g + 1 else 0) = _
    rw [hW]
  · by_contra hlt
    have key : ∀ S : Finset (Fin (m + 4)), ∑ g ∈ S, w i g = ∑ g ∈ univ.filter (fun g : Fin m => Fin.castAdd 4 g ∈ S), (v.fn i).fn g := fun S => by
      have h1 : ∑ g ∈ S, w i g = ∑ g, if g ∈ S then w i g else 0 := by simp
      rw [h1, Fin.sum_univ_add, sum_filter]
      simp only [hw1, hw2]; simp
    refine absurd (hX i j hij (Fin.castAdd 4 h) hh) (not_le.2 (hord i _ _ ?_))
    rw [key, key]
    refine lt_of_eq_of_lt ?_ ((not_le.1 hlt).trans_eq ?_)
    · refine sum_congr ?_ fun _ _ => rfl
      ext g; simp
    · refine sum_congr ?_ fun _ _ => rfl
      ext g; simp [Fin.ext_iff]

/-- the agent `i` takes the good `g`, which is worth at least all other goods together, and leaves -/
theorem skip_ok (v : Fin (n + 2) → Fin (m + 1) → ℕ) (i : Fin (n + 2)) (g : Fin (m + 1)) (hg : ∑ h, v i h ≤ 2 * v i g) (X : Fin m → Fin (n + 1))
    (hX : EFX0G (fun j h => v (i.succAbove j) (g.succAbove h)) X) :
    EFX0G v (Fin.insertNth (α := fun _ => Fin (n + 2)) g i fun h => i.succAbove (X h)) := by
  set Y : Fin (m + 1) → Fin (n + 2) := Fin.insertNth (α := fun _ => Fin (n + 2)) g i fun h => i.succAbove (X h) with hY
  have h1 : Y g = i := by rw [hY]; exact Fin.insertNth_apply_same (α := fun _ => Fin (n + 2)) g i _
  have h2 : ∀ h, Y (g.succAbove h) = i.succAbove (X h) := fun h => by rw [hY]; exact Fin.insertNth_apply_succAbove (α := fun _ => Fin (n + 2)) g i _ h
  have h3 : ∀ h, Y h = i → h = g := fun h hh => by
    by_contra hne
    obtain ⟨h', rfl⟩ := Fin.exists_succAbove_eq hne
    rw [h2] at hh; exact Fin.succAbove_ne i _ hh
  have h4 : ∀ j, (univ.filter fun h => Y h = i.succAbove j) = (univ.filter fun h => X h = j).map g.succAboveEmb := fun j => by
    ext h
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hh
      have hne : h ≠ g := fun e => by rw [e, h1] at hh; exact Fin.succAbove_ne i _ hh.symm
      obtain ⟨h', rfl⟩ := Fin.exists_succAbove_eq hne
      rw [h2] at hh
      exact ⟨h', Fin.succAbove_right_injective hh, rfl⟩
    · rintro ⟨h', rfl, rfl⟩; exact h2 h'
  intro p q hpq h hh
  by_cases hp : p = i
  · subst hp
    have e1 : ∑ x ∈ (univ.filter fun x => Y x = q).erase h, v p x ≤ ∑ x ∈ univ.erase g, v p x :=
      sum_le_sum_of_subset fun x hx => mem_erase.2 ⟨fun e => hpq (by rw [← h1, ← e]; exact (mem_filter.1 (mem_erase.1 hx).2).2), mem_univ x⟩
    have e2 : v p g ≤ ∑ x ∈ univ.filter (fun x => Y x = p), v p x := single_le_sum (f := v p) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ g, h1⟩)
    have e3 := add_sum_erase univ (v p) (mem_univ g)
    omega
  · by_cases hq : q = i
    · subst hq
      have : (univ.filter fun x => Y x = q).erase h = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro x hx
        exact (mem_erase.1 hx).1 ((h3 x (mem_filter.1 (mem_erase.1 hx).2).2).trans (h3 h hh).symm)
      rw [this]; simp
    · obtain ⟨p', rfl⟩ := Fin.exists_succAbove_eq hp
      obtain ⟨q', rfl⟩ := Fin.exists_succAbove_eq hq
      have hne : h ≠ g := fun e => hq (by rw [← hh, e, h1])
      obtain ⟨h', rfl⟩ := Fin.exists_succAbove_eq hne
      rw [h2] at hh
      have := hX p' q' (fun e => hpq (by rw [e])) h' (Fin.succAbove_right_injective hh)
      rw [h4, h4, sum_map, show g.succAbove h' = g.succAboveEmb h' from rfl, ← map_erase, sum_map]
      exact this
theorem heavy_ok (r : Tab m ℕ) : (∀ g, (heavy r).val = some g → ∑ h, r.fn h ≤ 2 * r.fn g) ∧ ((heavy r).val = none → ∀ g, 2 * r.fn g < ∑ h, r.fn h) := by
  have e : (sumT (all m) fun g => r.get g).val = ∑ h, r.fn h := sumT_fin _ _
  constructor
  · intro g hg
    have := (findT_some hg).2
    simp only [↓val_bind_iff, ↓op_dec, Tab.get_val, e] at this; exact this
  · intro h g
    have := findT_none.1 h g (List.mem_finRange g)
    simp only [ne_eq, ↓val_bind_iff, ↓op_dec, Tab.get_val, e] at this; omega
theorem solveTab_ok : ∀ (n m : ℕ) (hn : 0 < n) (v : Tab n (Tab m ℕ)), AtMost4 (fun i g => (v.fn i).fn g) →
    EFX0G (fun i g => (v.fn i).fn g) (solveTab n m hn v).val.fn
  | 0, _, hn, _, _ => absurd hn (lt_irrefl 0)
  | n + 1, 0, _, _, _ => fun _ _ _ h => h.elim0
  | 1, m + 1, _, _, _ => fun i j hij => absurd (Subsingleton.elim i j) hij
  | n + 2, m + 1, hn, v, h4 => by
    let e : Tab (n + 2) (Option (Fin (m + 1))) := (tab (n + 2) fun i => do heavy (← v.get i)).val
    have he : ∀ i, e.fn i = (heavy (v.fn i)).val := fun i => by rw [tab_val]; rfl
    unfold solveTab
    rw [Timed.bind_val, Timed.bind_val]
    cases hf : (findT (all (n + 2)) fun i => do op 1 (← e.get i).isSome).val with
    | none =>
      have hb : ∀ i, Balanced (fun i g => (v.fn i).fn g) i := fun i => by
        have h1 := findT_none.1 hf i (List.mem_finRange i)
        have h2 : e.fn i = none := by
          cases h : e.fn i with
          | none => rfl
          | some g => exact absurd (by change (e.fn i).isSome = true; rw [h]; rfl) h1
        rw [he] at h2
        have h3 := (heavy_ok (v.fn i)).2 h2
        refine ⟨?_, fun g _ => ?_⟩
        · by_contra h'
          push Not at h'
          have := h3 0
          rw [sum_eq_zero fun g _ => Nat.le_zero.1 (h' g)] at this; omega
        · have h5 := h3 g
          have h6 := add_sum_erase univ (v.fn i).fn (mem_univ g)
          dsimp only; omega
      obtain ⟨I, hr, hback⟩ := pad_ok v h4 hb
      have := hback _ (solveCore_ok hr 0)
      dsimp only
      rw [Timed.bind_val, Timed.bind_val]
      have e2 : (tab (m + 1) fun g => (solveCore (pad v).val 0).val.get ⟨g.1, by omega⟩).val.fn = fun g => (solveCore (pad v).val 0).val.fn (Fin.castAdd 4 g) := by
        funext g; rw [tab_val]; rfl
      rw [e2]; exact this
    | some i =>
      have h1 : (e.fn i).isSome = true := (findT_some hf).2
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h1
      let v' : Tab (n + 1) (Tab m ℕ) := (tab (n + 1) fun j => do
        let r ← op 2 (i.succAbove j)
        let r ← v.get r
        tab m fun h => do
          let h ← op 2 (g.succAbove h)
          r.get h).val
      have hv' : ∀ j h, (v'.fn j).fn h = (v.fn (i.succAbove j)).fn (g.succAbove h) := fun j h => by
        rw [tab_val]; simp only [Timed.bind_val, op_val, Tab.get_val, tab_val]
      have h5 : AtMost4 fun j h => (v'.fn j).fn h := fun j => by
        refine le_trans ?_ (h4 (i.succAbove j))
        rw [← card_map g.succAboveEmb]
        refine card_le_card fun x hx => ?_
        obtain ⟨h, hh, rfl⟩ := mem_map.1 hx
        have := (mem_filter.1 hh).2
        change 0 < (v'.fn j).fn h at this
        rw [hv'] at this
        exact mem_filter.2 ⟨mem_univ _, this⟩
      have h6 := solveTab_ok (n + 1) m (Nat.succ_pos n) v' h5
      simp only [hv'] at h6
      have h7 := skip_ok (fun i g => (v.fn i).fn g) i g ((heavy_ok (v.fn i)).1 g (by rw [← he, hg])) _ h6
      have hgg : (e.get i).val.getD 0 = g := by rw [Tab.get_val, hg]; rfl
      dsimp only
      rw [Timed.bind_val, Timed.bind_val, Timed.bind_val, Timed.bind_val, op_val, hgg]
      have e2 : (tab (m + 1) fun h => do
        op 6 (Fin.insertNth (α := fun _ => Fin (n + 2)) g i (fun h => i.succAbove ((solveTab (n + 1) m (Nat.succ_pos n) v').val.fn h)) h)).val.fn =
          Fin.insertNth (α := fun _ => Fin (n + 2)) g i fun h => i.succAbove ((solveTab (n + 1) m (Nat.succ_pos n) v').val.fn h) := by
        funext h; rw [tab_val]; rfl
      exact (congrArg (EFX0G fun i g => (v.fn i).fn g) e2).mpr h7

/-- **the allocation of the algorithm is EFX₀** -/
theorem solve_ok {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℕ) (h4 : AtMost4 v) :
    EFX0G v (solveTab n m hn (tab n fun i => tab m fun g => op 1 (v i g)).val).val.fn := by
  have e : (fun i g => ((tab n fun i => tab m fun g => op 1 (v i g)).val.fn i).fn g) = v := by
    funext i g; rw [tab_val, tab_val]; rfl
  have := solveTab_ok n m hn (tab n fun i => tab m fun g => op 1 (v i g)).val (by rw [e]; exact h4)
  rwa [e] at this

end EFX.K4.Run
