import Lean4k.Run.Cost
/-! # Section 8: the number of steps of one improvement -/
set_option autoImplicit false
open Finset
namespace EFX.K4.Run
variable {n m : ℕ} (D : Data n m)

theorem pointer_steps (P : St n m) (y : Fin n) : (pointer D P y).steps ≤ 420 * (n + 1) := by
  have h1 := findT_le (l := all n) (k := 260) (p := lowAt D P (P.get y).val) fun i => by simp [lowAt, isLow_steps]
  have h2 := findT_le (l := all n) (k := 151) (p := fun i => claims D P i (P.get y).val) fun i => (claims_steps D P _ _).le
  rw [len] at h1 h2
  have e : (pointer D P y).steps ≤ 1 + ((n * (260 + 1) + 1) + ((n * (151 + 1) + 1) + 2)) := by
    unfold pointer; exact Nat.add_le_add le_rfl (Nat.add_le_add h1 (Nat.add_le_add h2 le_rfl))
  exact e.trans (by omega)
theorem smallAt_steps (P : St n m) (t : Tab n Bool) (i : Fin n) : (smallAt D P t i).steps ≤ 2476 := by
  have h1 := anyT_le (l := (subs D i).val) (k := 151) (p := fun T => claims D P i T) fun T => (claims_steps D P _ _).le
  rw [(subs_steps D i).2] at h1
  simp only [smallAt, Timed.bind_steps, op_steps, Tab.get_steps, (subs_steps D i).1]; omega
theorem prepare_steps (P : St n m) (F : Fu n m) (μ : ℕ × ℕ × ℕ) (noF : Fu n m) :
    (prepare D P F μ noF).steps ≤ 4000 * (n + 1) ^ 2 + 4 * (n + 1) * (m + 1) := by
  have h1 := tab_le (isFrozen_steps D P)
  have h2 := fun t => tab_le (smallAt_steps D P t)
  have h3 := fun t => tab_le (k := 32) (f := softAt D P t) fun i => by simp [softAt, isMild_steps]
  have h4 := tab_le (k := 115) (f := fun i => do isMid D i (← P.get i)) fun i => by simp [isMid_steps]
  have h5 := fun t => tab_le (k := 34) (f := bigAt D P t) fun i => by simp [bigAt, isLazy_steps]
  have h6 := tab_le (pointer_steps D P)
  have h7 := fun t => tab_le (k := 260 * (n + 1) + 5) (f := inWAt D P F t) fun i => by
    have := isLeader_steps D P i
    simp only [inWAt, Timed.bind_steps, op_steps, Tab.get_steps]; omega
  have h8 := tab_le (k := 5) (f := keyAt D P) fun i => by simp [keyAt]
  have h9 := tab_le (isLeft_steps P)
  have e : (prepare D P F μ noF).steps ≤ n * (634 * (n + 1) + 1) + (n * (2476 + 1) + (n * (32 + 1) + (n * (115 + 1) + (n * (34 + 1) + (n * (420 * (n + 1) + 1) +
      (n * (260 * (n + 1) + 5 + 1) + (n * (5 + 1) + (m * (3 * (n + 1) + 1) + 0)))))))) := by
    unfold prepare
    exact Nat.add_le_add h1 (Nat.add_le_add (h2 _) (Nat.add_le_add (h3 _) (Nat.add_le_add h4 (Nat.add_le_add (h5 _) (Nat.add_le_add h6
      (Nat.add_le_add (h7 _) (Nat.add_le_add h8 (Nat.add_le_add h9 le_rfl))))))))
  exact e.trans (by nlinarith)

variable (c : Ctx n m)
theorem next_steps (l : Lo n m) (y : Fin n) : (next c l y).steps = 4 := by simp [next]
theorem giftOf_steps (l : Lo n m) (y : Fin n) : (giftOf c l y).steps = 9 := by simp [giftOf]
theorem walk_steps (l : Lo n m) (y : Fin n) : (walk c l y).steps ≤ 7 * (n + 1) := by
  have h1 := tab_le (n := n) (k := 0) (f := fun _ => (pure y : Timed (Fin n))) fun _ => le_rfl
  have h2 := loopT_le (l := all n) (k := 5) (f := fun (p : Tab n (Fin n) × Fin n) i => do
    let W ← p.1.set i p.2
    let z ← next c l p.2
    return (W, z)) (fun s a => by simp [next_steps]) ((tab n fun _ => pure y).val, y)
  rw [len] at h2
  have e : (walk c l y).steps ≤ n * (0 + 1) + ((n * (5 + 1) + 1) + 0) := by
    unfold walk; exact Nat.add_le_add h1 (Nat.add_le_add h2 le_rfl)
  exact e.trans (by omega)
theorem holding_steps (x : Fin n) (S H : Finset (Fin m)) : (holding D c x S H).steps = 168 := by
  simp [holding, claims_steps, names_steps]
theorem ring_steps (l : Lo n m) (W : Tab n (Fin n)) (S₀ : Finset (Fin m)) (k : Fin n) (e : Bool) : (ring D c l W S₀ k e).steps ≤ 210 * (n + 1) ^ 2 := by
  refine (tab_le (k := 5 * n + 206) fun x => ?_).trans (by nlinarith)
  have h1 := findT_le (l := all n) (k := 4) (p := fun i => do op 3 (decide (i ≤ k ∧ (← W.get i) = x))) fun _ => by simp
  rw [len] at h1
  rw [Timed.bind_steps, Timed.bind_steps, Tab.get_steps]
  cases (findT (all n) fun i => do op 3 (decide (i ≤ k ∧ (← W.get i) = x))).val with
  | none => simp only [Timed.pure_steps]; omega
  | some i => simp only [Timed.bind_steps, op_steps, Tab.get_steps, rel_steps, giftOf_steps, holding_steps]; omega
theorem tryRings_steps (l : Lo n m) (o : Option (Fin n × Finset (Fin m))) : (tryRings D c l o).steps ≤ 480000 * (n + 1) ^ 4 := by
  have h1 : ∀ (W : Tab n (Fin n)) (F' : Fu n m) (k : Fin n) (S₀ : Finset (Fin m)), (do
      let Q ← ring D c l W S₀ k false
      let Q' ← ring D c l W S₀ k true
      orT (check D c.μ Q c.noF) (orT (check D c.μ Q' c.noF) (orT (check D c.μ Q c.F) (check D c.μ Q F'))) : Timed _).steps ≤ 29620 * (n + 1) ^ 2 := by
    intro W F' k S₀
    rw [Timed.bind_steps, Timed.bind_steps]
    have k1 := ring_steps D c l W S₀ k false
    have k2 := ring_steps D c l W S₀ k true
    generalize (ring D c l W S₀ k false).val = Q
    generalize (ring D c l W S₀ k true).val = Q'
    have k3 := orT_le (check D c.μ Q c.noF) (orT (check D c.μ Q' c.noF) (orT (check D c.μ Q c.F) (check D c.μ Q F')))
    have k4 := orT_le (check D c.μ Q' c.noF) (orT (check D c.μ Q c.F) (check D c.μ Q F'))
    have k5 := orT_le (check D c.μ Q c.F) (check D c.μ Q F')
    have c1 := check_steps D Q c.μ c.noF
    have c2 := check_steps D Q' c.μ c.noF
    have c3 := check_steps D Q c.μ c.F
    have c4 := check_steps D Q c.μ F'
    generalize (n + 1) ^ 2 = N at *
    omega
  have h2 : ∀ (W : Tab n (Fin n)) (F' : Fu n m) (L : List (Finset (Fin m))) (_ : L.length = 16), (tryT (all n) fun k => tryT L fun S₀ => do
      let Q ← ring D c l W S₀ k false
      let Q' ← ring D c l W S₀ k true
      orT (check D c.μ Q c.noF) (orT (check D c.μ Q' c.noF) (orT (check D c.μ Q c.F) (check D c.μ Q F')))).steps ≤ n * (16 * (29620 * (n + 1) ^ 2 + 1) + 1 + 1) + 1 := by
    intro W F' L hL
    have := tryT_le (l := all n) fun k => tryT_le (l := L) (h1 W F' k)
    rwa [len, hL] at this
  refine (tryT_le (k := 7 * (n + 1) + (36 + (1 + (n * (16 * (29620 * (n + 1) ^ 2 + 1) + 1 + 1) + 1)))) fun y => ?_).trans ?_
  · rw [Timed.bind_steps, Timed.bind_steps, Timed.bind_steps]
    exact Nat.add_le_add (walk_steps c l y) (Nat.add_le_add (subs_steps D y).1.le (Nat.add_le_add le_rfl (h2 _ _ _ (subs_steps D y).2)))
  · rw [len]
    have : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
    zify
    rw [← sub_nonneg]
    ring_nf
    positivity

/-! ### Offers -/

theorem pileOf_steps (l : Lo n m) : (pileOf c l).steps ≤ 5 * (m + 1) := by
  refine (tab_le (k := 4) fun g => ?_).trans (by omega)
  simp
theorem ownerOf_steps (P : St n m) (h : Tab m (Option (Fin n))) (g : Fin m) (z : Fin n) : (ownerOf P h g z).steps ≤ 6 * (n + 1) := by
  have h1 := findT_le (l := all n) (k := 2) (p := fun i => do op 1 (decide (g ∈ (← P.get i)))) fun _ => by simp
  rw [len] at h1
  have e : (ownerOf P h g z).steps ≤ (n * (2 + 1) + 1) + (1 + 2) := by unfold ownerOf; exact Nat.add_le_add h1 le_rfl
  exact e.trans (by omega)
theorem inside_steps {k : ℕ} {q : Fin m → Timed Bool} (h : ∀ g, (q g).steps ≤ k) (t : ℕ) (x : Fin n) (T : Finset (Fin m)) :
    (inside D q t x T).steps ≤ 4 * k + 24 := by
  unfold inside
  rw [Timed.bind_steps, names_steps]
  dsimp only
  rw [Timed.bind_steps]
  have := allT_le (l := [D.a.fn x, D.b.fn x, D.c.fn x, D.d.fn x]) (k := k + 3) (p := fun g => do
    let r ← q g
    op 3 (!decide (g ∈ T) || r)) fun g => by have := h g; simp only [Timed.bind_steps, op_steps]; omega
  exact (Nat.add_le_add_left (Nat.add_le_add_right this 3) 4).trans (by simp only [List.length_cons, List.length_nil]; omega)
theorem least_steps {k : ℕ} (i : Fin n) {q : Fin n → Finset (Fin m) → Timed Bool} (h : ∀ x T, (q x T).steps ≤ k) :
    (least D c i q).steps ≤ (n + 1) * (2600 + 16 * k) := by
  refine (loopT_le (k := 36 + (16 * (159 + k + 1) + 1)) (fun s x => ?_) none).trans (by rw [len]; nlinarith)
  rw [Timed.bind_steps, (subs_steps D x).1]
  have := loopT_le (l := (subs D x).val) (k := 159 + k) (f := fun r T => do
      let y ← claims D c.P x T
      let z ← q x T
      op 8 (if x ≠ i ∧ y = true ∧ z = true ∧ (∀ p ∈ r, T.card < p.2.card) then some (x, T) else r)) (fun r T => by
        have := h x T; simp only [Timed.bind_steps, op_steps, claims_steps]; omega) s
  rw [(subs_steps D x).2] at this
  exact Nat.add_le_add_left this _
theorem fullLoad_steps : (fullLoad c).steps ≤ 13 * (n + 1) + 6 * (n + 1) * (m + 1) := by
  have h1 := tab_le (n := n) (k := 2) (f := fun i => do op 1 (← c.F.get i).isSome) fun _ => by simp
  have h2 := tab_le (n := n) (k := 0) (f := fun _ => (pure false : Timed Bool)) fun _ => le_rfl
  have h3 := tab_le (n := n) (k := 3) (f := fun i => do op 2 (((← c.F.get i).map Prod.fst).getD i)) fun _ => by simp
  have h4 := tab_le (n := n) (k := 3) (f := fun i => do op 2 (((← c.F.get i).map Prod.snd).getD ∅)) fun _ => by simp
  have h5 := fun T : St n m => tab_le (n := m) (k := n * 3 + 1 + 2) (f := fun g => do
    let i ← findT (all n) fun i => do op 1 (decide (g ∈ (← T.get i)))
    op 1 (if ← c.left.get g then i else none)) fun g => by
      have h1 := findT_le (l := all n) (k := 2) (p := fun i => do op 1 (decide (g ∈ (← T.get i)))) fun _ => by simp
      rw [len] at h1
      rw [Timed.bind_steps]; exact Nat.add_le_add h1 (by simp)
  have e : (fullLoad c).steps ≤ n * (2 + 1) + (n * (0 + 1) + (n * (3 + 1) + (n * (3 + 1) + (m * (n * 3 + 1 + 2 + 1) + 0)))) := by
    unfold fullLoad; exact Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4 (Nat.add_le_add (h5 _) le_rfl))))
  exact e.trans (by nlinarith)
theorem restOf_steps (l : Lo n m) (y : Fin n) : (restOf D c l y).steps ≤ 28 * (n + 1) + 24 * (n + 1) * (m + 1) := by
  have h1 := pileOf_steps c l
  have h2 := fun Z : Tab m Bool => sumT_le (l := all m) (k := 2) (p := fun g => do
    let z ← Z.get g
    op 1 (if z then 1 else 0)) fun _ => by simp
  have h3 := fun (Z : Tab m Bool) (B : Finset (Fin m)) (k : ℕ) => tab_le (n := n) (k := 20) (f := fun j => do
    let c' ← D.c.get j
    let d ← D.d.get j
    let so ← c.soft.get j
    let lo ← l.L.get j
    let z ← Z.get c'
    let w ← Z.get d
    op 14 (decide (j ≠ y ∧ so = true ∧ ¬ lo = true ∧ (c' ∈ B ∨ z = true) ∧ (d ∈ B ∨ w = true) ∧ 2 < B.card + k))) fun _ => by simp
  have h4 := fun (Z : Tab m Bool) => tab_le (n := n) (k := 4) (f := fun j => do
    let c' ← D.c.get j
    let d ← D.d.get j
    let z ← Z.get c'
    op 1 (if z then c' else d)) fun _ => by simp
  have h5 := fun (t : Tab n Bool) (q : Tab n (Fin m)) => tab_le (n := m) (k := (n * 5 + 1) + (1 + 6 * (n + 1))) (f := fun g => do
    let j ← findT (all n) fun j => do
      let u ← t.get j
      let w ← q.get j
      op 2 (u && decide (w = g))
    ownerOf c.P l.h g (← op 1 (j.getD y))) fun g => by
      have h1 := findT_le (l := all n) (k := 4) (p := fun j => do
        let u ← t.get j
        let w ← q.get j
        op 2 (u && decide (w = g))) fun _ => by simp
      rw [len] at h1
      rw [Timed.bind_steps]; exact Nat.add_le_add h1 (Nat.add_le_add le_rfl (ownerOf_steps _ _ _ _))
  simp only [len] at h2
  have e : (restOf D c l y).steps ≤ 5 * (m + 1) + ((m * (2 + 1) + 1) + (1 + (n * (20 + 1) + (n * (4 + 1) + m * ((n * 5 + 1) + (1 + 6 * (n + 1)) + 1))))) := by
    unfold restOf; exact Nat.add_le_add h1 (Nat.add_le_add (h2 _) (Nat.add_le_add le_rfl (Nat.add_le_add (h3 _ _ _) (Nat.add_le_add (h4 _) (h5 _ _)))))
  exact e.trans (by nlinarith)
theorem offerSmall_steps (X : Tab m (Fin n)) (y : Fin n) : (offerSmall D c X y).steps ≤ 3300 * (n + 1) + 3 * (m + 1) := by
  have h1 := sumT_le (l := all m) (k := 2) (p := fun g => do
    let o ← X.get g
    op 1 (if o = y then 1 else 0)) fun _ => by simp
  rw [len] at h1
  unfold offerSmall
  rw [Timed.bind_steps, Timed.bind_steps, names_steps]
  dsimp only
  rw [Timed.bind_steps, Timed.bind_steps, Timed.bind_steps, Tab.get_steps, Tab.get_steps, Tab.get_steps]
  refine (Nat.add_le_add h1 (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (least_steps D c y (k := 42) fun x T => ?_) _) _) _) _)).trans (by omega)
  rw [Timed.bind_steps]
  exact Nat.add_le_add_right (inside_steps D (k := 2) (fun g => by simp) _ _ _) 10
theorem addTo_steps (l : Lo n m) (y x : Fin n) (T : Finset (Fin m)) : (addTo l y x T).steps = 3 := by simp [addTo]
theorem storeTo_steps (l : Lo n m) (y : Fin n) (T : Finset (Fin m)) : (storeTo c l y T).steps ≤ 6 * (m + 1) := by
  have := tab_le (n := m) (k := 5) (f := fun g => do
    let o ← l.h.get g
    let f ← c.left.get g
    op 3 (if f && decide (g ∈ T) then some y else o)) fun _ => by simp
  have e : (storeTo c l y T).steps ≤ m * (5 + 1) + 0 := by unfold storeTo; exact Nat.add_le_add this le_rfl
  exact e.trans (by omega)
theorem loadSmall_steps (s : Out n m ⊕ Lo n m) (y : Fin n) : (loadSmall D c s y).steps ≤ 490000 * (n + 1) ^ 4 + 45 * (n + 1) * (m + 1) := by
  have hN : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN' : n + 1 ≤ (n + 1) ^ 4 := by simpa using Nat.pow_le_pow_right (n := n + 1) (by omega) (by omega : 1 ≤ 4)
  have hM : m + 1 ≤ (n + 1) * (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
  cases s with
  | inl o => simp [loadSmall]
  | inr l =>
    simp only [loadSmall]
    rw [Timed.bind_steps, Timed.bind_steps, Tab.get_steps, Tab.get_steps, Timed.bind_steps, op_steps]
    split_ifs
    · simp only [Timed.pure_steps]; omega
    rw [Timed.bind_steps]
    have h1 := restOf_steps D c l y
    generalize (restOf D c l y).val = X
    rw [Timed.bind_steps]
    have h2 := finish_steps D c.P X
    simp only [Nat.mul_assoc] at h1 h2 ⊢
    generalize (n + 1) * (m + 1) = K at *
    cases (finish D c.P X).val with
    | some X => simp only [Timed.pure_steps]; omega
    | none =>
      dsimp only
      rw [Timed.bind_steps]
      have h3 := offerSmall_steps D c X y
      cases (offerSmall D c X y).val with
      | none => simp only [Timed.pure_steps]; omega
      | some p =>
        obtain ⟨x, T⟩ := p
        dsimp only
        rw [Timed.bind_steps, addTo_steps, Timed.bind_steps]
        have h4 := storeTo_steps c (addTo l y x T).val y T
        generalize (storeTo c (addTo l y x T).val y T).val = l'
        rw [Timed.bind_steps]
        have h5 := tryRings_steps D c l' none
        cases (tryRings D c l' none).val <;> simp only [Timed.pure_steps] <;> omega
theorem inside_union_steps (B : Finset (Fin m)) (U : Tab m Bool) (t : ℕ) (x : Fin n) (T : Finset (Fin m)) : (inside D (fun g => do
    let u ← U.get g
    op 2 (decide (g ∈ B) || u)) t x T).steps ≤ 36 := inside_steps D (k := 3) (fun g => by simp) _ _ _
theorem takeGoods_steps (Z : Tab m Bool) (v : Fin n) : (takeGoods D c Z v).steps ≤ 3120 * (n + 1) * (m + 1) := by
  have h1 := tab_le (n := m) (k := 0) (f := fun _ => (pure false : Timed Bool)) fun _ => le_rfl
  have h2 := fun s => loopT_le (l := all m) (k := 8 + (n + 1) * (2518 + 16 * 36)) (f := fun (r : Tab m Bool × ℕ × Option (Fin m)) g => do
    let z ← Z.get g
    let e ← op 3 (r.2.2.isSome || !z)
    if e then return r
    else do
      let U ← r.1.set g true
      let k ← op 1 (r.2.1 + 1)
      let k' ← op 2 ((c.P.get v).val.card + k)
      let b ← anyClaim D c.P v fun x T => inside D (fun g => do
        let u ← U.get g
        op 2 (decide (g ∈ (c.P.get v).val) || u)) k' x T
      return (U, k, if b then some g else none)) (fun r g => by
        rw [Timed.bind_steps, Tab.get_steps, Timed.bind_steps, op_steps]
        split_ifs
        · simp only [Timed.pure_steps]; omega
        · rw [Timed.bind_steps, Tab.set_steps, Timed.bind_steps, op_steps, Timed.bind_steps, op_steps, Timed.bind_steps, Timed.pure_steps]
          have := anyClaim_steps D c.P v (k := 36) (q := fun x T => inside D (fun g' => do
            let u ← (r.1.set g true).val.get g'
            op 2 (decide (g' ∈ (c.P.get v).val) || u)) (op 2 ((c.P.get v).val.card + (op 1 (r.2.1 + 1)).val)).val x T) fun x T => inside_union_steps D _ _ _ _ _
          omega) s
  simp only [len] at h2
  have e : (takeGoods D c Z v).steps ≤ 1 + (m * (0 + 1) + (m * (8 + (n + 1) * (2518 + 16 * 36) + 1) + 1)) := by
    unfold takeGoods; exact Nat.add_le_add le_rfl (Nat.add_le_add h1 (h2 _))
  exact e.trans (by nlinarith)
theorem offerBig_steps (U : Tab m Bool) (k : ℕ) (v : Fin n) : (offerBig D c U k v).steps ≤ 3180 * (n + 1) := by
  have := least_steps D c v (k := 36) (q := fun x T => inside D (fun g => do
    let u ← U.get g
    op 2 (decide (g ∈ (c.P.get v).val) || u)) ((c.P.get v).val.card + k) x T) fun x T => inside_union_steps D _ _ _ _ _
  have e : (offerBig D c U k v).steps ≤ 1 + (2 + (n + 1) * (2600 + 16 * 36)) := by unfold offerBig; exact Nat.add_le_add le_rfl (Nat.add_le_add le_rfl this)
  exact e.trans (by omega)
theorem release_steps (l : Lo n m) (v : Fin n) (U : Tab m Bool) (g : Fin m) : (release c l v U g).steps ≤ 23 * (n + 1) + 10 * (m + 1) := by
  have h1 := walk_steps c l v
  unfold release
  rw [Timed.bind_steps]
  generalize (walk c l v).val = W
  have h2 := findT_le (l := all n) (k := 4) (p := fun i => do
    let y ← W.get i
    let w ← c.inW.get y
    op 2 (decide (i.1 ≠ 0) && w)) fun _ => by simp
  have h3 := findT_le (l := all n) (k := 5) (p := fun i => do
    let y ← W.get i
    let lo ← l.L.get y
    let f ← c.frozen.get y
    op 2 !(lo || f)) fun _ => by simp
  rw [len] at h2 h3
  rw [Timed.bind_steps, Timed.bind_steps]
  cases (findT (all n) fun i => do
    let y ← W.get i
    let w ← c.inW.get y
    op 2 (decide (i.1 ≠ 0) && w)).val with
  | none => simp only [Timed.pure_steps]; omega
  | some i =>
    cases (findT (all n) fun i => do
      let y ← W.get i
      let lo ← l.L.get y
      let f ← c.frozen.get y
      op 2 !(lo || f)).val with
    | none => simp only [Timed.pure_steps]; omega
    | some j =>
      dsimp only
      rw [Timed.bind_steps, op_steps, Timed.bind_steps, Timed.bind_steps, Timed.bind_steps, Timed.bind_steps, Timed.pure_steps, Tab.get_steps, Tab.get_steps, Tab.set_steps]
      generalize (W.get (op 1 (⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩ : Fin n)).val).val = y
      have h4 := tab_le (n := m) (k := 9) (f := fun g' => do
        let o ← l.h.get g'
        let u ← U.get g'
        op 7 (if g' = g then (if y = v then none else some y) else if u then some v else if o = some y then none else o)) fun _ => by simp
      omega
theorem loadBig_steps (s : Out n m ⊕ (Lo n m × Fin n)) (t : Fin n) : (loadBig D c s t).steps ≤ 500000 * (n + 1) ^ 4 + 3250 * (n + 1) * (m + 1) := by
  have hN : (n + 1) ^ 2 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hN' : n + 1 ≤ (n + 1) ^ 4 := by simpa using Nat.pow_le_pow_right (n := n + 1) (by omega) (by omega : 1 ≤ 4)
  have hM : m + 1 ≤ (n + 1) * (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
  cases s with
  | inl o => simp [loadBig]
  | inr p =>
    obtain ⟨l, v⟩ := p
    simp only [loadBig]
    have h1 := pileOf_steps c l
    rw [Timed.bind_steps]
    generalize (pileOf c l).val = Z
    have h2 := takeGoods_steps D c Z v
    rw [Timed.bind_steps]
    obtain ⟨U, k, e⟩ := (takeGoods D c Z v).val
    have h3 := tab_le (n := m) (k := 6 * (n + 1)) (f := fun g => ownerOf c.P l.h g v) fun g => ownerOf_steps _ _ _ _
    have h3' : m * (6 * (n + 1) + 1) ≤ 7 * ((n + 1) * (m + 1)) := by nlinarith
    simp only [Nat.mul_assoc] at h2 ⊢
    cases e with
    | none =>
      dsimp only
      rw [Timed.bind_steps, Timed.bind_steps]
      have h4 := finish_steps D c.P (tab m fun g => ownerOf c.P l.h g v).val
      simp only [Nat.mul_assoc] at h4
      generalize (n + 1) * (m + 1) = K at *
      cases (finish D c.P (tab m fun g => ownerOf c.P l.h g v).val).val <;> simp only [Timed.pure_steps] <;> omega
    | some g =>
      dsimp only
      rw [Timed.bind_steps]
      have h4 := offerBig_steps D c U k v
      generalize (n + 1) * (m + 1) = K at *
      cases (offerBig D c U k v).val with
      | none => simp only [Timed.pure_steps]; omega
      | some p =>
        obtain ⟨x, T⟩ := p
        dsimp only
        rw [Timed.bind_steps, Tab.set_steps, Timed.bind_steps]
        have h5 := orT_le (check D c.μ c.P (c.F.set v (some (x, T))).val) (tryRings D c l (some (x, T)))
        have h6 := check_steps D c.P c.μ (c.F.set v (some (x, T))).val
        have h7 := tryRings_steps D c l (some (x, T))
        cases (orT (check D c.μ c.P (c.F.set v (some (x, T))).val) (tryRings D c l (some (x, T)))).val with
        | some C => simp only [Timed.pure_steps]; omega
        | none =>
          dsimp only
          rw [Timed.bind_steps, addTo_steps, Timed.bind_steps]
          have h8 := release_steps c (addTo l v x T).val v U g
          cases (release c (addTo l v x T).val v U g).val <;> simp only [Timed.pure_steps] <;> omega

/-! ### One improvement -/

theorem phases_steps (z : Fin n) : (phases D c z).steps ≤ 1500000 * (n + 1) ^ 5 + 3350 * (n + 1) ^ 2 * (m + 1) := by
  have h1 := fullLoad_steps c
  have h2 := tryRings_steps D c (fullLoad c).val none
  have h3 := loopT_le (l := all n) (f := loadSmall D c) (loadSmall_steps D c) (.inr (fullLoad c).val)
  have h4 := fun s => loopT_le (l := all n) (f := loadBig D c) (loadBig_steps D c) s
  simp only [len] at h3 h4
  -- the bounds in terms of the two monomials
  have a1 : 13 * (n + 1) + 6 * (n + 1) * (m + 1) ≤ 13 * (n + 1) ^ 5 + 6 * ((n + 1) ^ 2 * (m + 1)) := by
    have : n + 1 ≤ (n + 1) ^ 5 := by simpa using Nat.pow_le_pow_right (n := n + 1) (by omega) (by omega : 1 ≤ 5)
    have : (n + 1) * (m + 1) ≤ (n + 1) ^ 2 * (m + 1) := Nat.mul_le_mul_right _ (by nlinarith)
    rw [Nat.mul_assoc]; omega
  have a2 : 480000 * (n + 1) ^ 4 ≤ 480000 * (n + 1) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have a3 : n * (490000 * (n + 1) ^ 4 + 45 * (n + 1) * (m + 1) + 1) + 1 ≤ 490001 * (n + 1) ^ 5 + 45 * ((n + 1) ^ 2 * (m + 1)) := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have e5 : (n + 1) ^ 5 = (n + 1) ^ 4 * (n + 1) := pow_succ _ _
    have e2 : (n + 1) ^ 2 * (m + 1) = (n + 1) * ((n + 1) * (m + 1)) := by ring
    rw [e5, e2, Nat.mul_assoc 45]
    generalize (n + 1) ^ 4 = A at *; generalize (n + 1) * (m + 1) = B; nlinarith
  have a4 : n * (500000 * (n + 1) ^ 4 + 3250 * (n + 1) * (m + 1) + 1) + 1 ≤ 500001 * (n + 1) ^ 5 + 3250 * ((n + 1) ^ 2 * (m + 1)) := by
    have : 1 ≤ (n + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have e5 : (n + 1) ^ 5 = (n + 1) ^ 4 * (n + 1) := pow_succ _ _
    have e2 : (n + 1) ^ 2 * (m + 1) = (n + 1) * ((n + 1) * (m + 1)) := by ring
    rw [e5, e2, Nat.mul_assoc 3250]
    generalize (n + 1) ^ 4 = A at *; generalize (n + 1) * (m + 1) = B; nlinarith
  have a5 : n * 5 + 1 ≤ 5 * (n + 1) ^ 5 := by
    have : n + 1 ≤ (n + 1) ^ 5 := by simpa using Nat.pow_le_pow_right (n := n + 1) (by omega) (by omega : 1 ≤ 5)
    omega
  have a6 : m * 1 + (m * (6 * (n + 1) + 1) + (2980 * (n + 1) ^ 2 + 12 * (n + 1) * (m + 1))) ≤ 2980 * (n + 1) ^ 5 + 20 * ((n + 1) ^ 2 * (m + 1)) := by
    have k1 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have k2 : (n + 1) * (m + 1) ≤ (n + 1) ^ 2 * (m + 1) := Nat.mul_le_mul_right _ (by nlinarith)
    have k3 : m + 1 ≤ (n + 1) * (m + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have k4 : m * (6 * (n + 1) + 1) ≤ 6 * ((n + 1) * (m + 1)) + (m + 1) := by nlinarith
    rw [Nat.mul_assoc 12]; omega
  simp only [Nat.mul_assoc 3350]
  unfold phases
  rw [Timed.bind_steps, Timed.bind_steps]
  cases (tryRings D c (fullLoad c).val none).val with
  | some C => simp only [Timed.pure_steps]; generalize (n + 1) ^ 5 = A at *; generalize (n + 1) ^ 2 * (m + 1) = B at *; omega
  | none =>
    dsimp only
    rw [Timed.bind_steps]
    cases (loopT (all n) (.inr (fullLoad c).val) (loadSmall D c)).val with
    | inl o => simp only [Timed.pure_steps]; generalize (n + 1) ^ 5 = A at *; generalize (n + 1) ^ 2 * (m + 1) = B at *; omega
    | inr l =>
      dsimp only
      rw [Timed.bind_steps]
      have h5 := findT_le (l := all n) (k := 4) (p := fun v => do
        let b ← c.big.get v
        let lo ← l.L.get v
        op 2 (b && !lo)) fun _ => by simp
      rw [len] at h5
      cases (findT (all n) fun v => do
        let b ← c.big.get v
        let lo ← l.L.get v
        op 2 (b && !lo)).val with
      | none =>
        dsimp only
        rw [Timed.bind_steps, Timed.bind_steps, Timed.bind_steps, op_steps]
        have h6 := tab_le (n := m) (k := 0) (f := fun _ => (pure none : Timed (Option (Fin n)))) fun _ => le_rfl
        have h7 := tab_le (n := m) (k := 6 * (n + 1)) (f := fun g => ownerOf c.P (tab m fun _ => (pure none : Timed (Option (Fin n)))).val g z) fun g => ownerOf_steps _ _ _ _
        have h8 := finish_steps D c.P (tab m fun g => ownerOf c.P (tab m fun _ => (pure none : Timed (Option (Fin n)))).val g z).val
        have h9 := (Nat.add_le_add h6 (Nat.add_le_add h7 h8)).trans a6
        generalize (n + 1) ^ 5 = A at *; generalize (n + 1) ^ 2 * (m + 1) = B at *; omega
      | some v =>
        dsimp only
        rw [Timed.bind_steps]
        have h6 := h4 (.inr (l, v))
        cases (loopT (all n) (.inr (l, v)) (loadBig D c)).val <;> simp only [Timed.pure_steps] <;>
          generalize (n + 1) ^ 5 = A at * <;> generalize (n + 1) ^ 2 * (m + 1) = B at * <;> omega
theorem tryAlone_steps (P : St n m) (μ : ℕ × ℕ × ℕ) (noF : Fu n m) : (tryAlone D P μ noF).steps ≤ 116900 * (n + 1) ^ 3 := by
  refine (tryT_le (k := 36 + (16 * (1 + 7300 * (n + 1) ^ 2 + 1) + 1)) fun i => ?_).trans ?_
  · rw [Timed.bind_steps, (subs_steps D i).1]
    have := tryT_le (l := (subs D i).val) (k := 1 + 7300 * (n + 1) ^ 2) (f := fun T => do check D μ (← P.set i T) noF) fun T => by
      rw [Timed.bind_steps, Tab.set_steps]; exact Nat.add_le_add_left (check_steps D _ _ _) 1
    rw [(subs_steps D i).2] at this
    exact Nat.add_le_add_left this _
  · rw [len]
    have : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
    zify
    rw [← sub_nonneg]
    ring_nf
    positivity
theorem improve_steps (z : Fin n) (P : St n m) (F : Fu n m) : (improve D z P F).steps ≤ 1700000 * (n + 1) ^ 5 + 3450 * (n + 1) ^ 2 * (m + 1) := by
  have k1 : n + 1 ≤ (n + 1) ^ 5 := by simpa using Nat.pow_le_pow_right (n := n + 1) (by omega) (by omega : 1 ≤ 5)
  have k2 : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have k3 : (n + 1) ^ 3 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have k4 : (n + 1) * (m + 1) ≤ (n + 1) ^ 2 * (m + 1) := Nat.mul_le_mul_right _ (by nlinarith)
  have h1 := measure_steps D P F
  have h2 := tab_le (n := n) (k := 0) (f := fun _ => (pure none : Timed (Option (Fin n × Finset (Fin m))))) fun _ => le_rfl
  unfold improve
  rw [Timed.bind_steps, Timed.bind_steps, Timed.bind_steps]
  generalize (measure D P F).val = μ
  generalize (tab n fun _ => (pure none : Timed (Option (Fin n × Finset (Fin m))))).val = noF
  have h3 := tryAlone_steps D P μ noF
  rw [Nat.mul_assoc 3450]
  cases (tryAlone D P μ noF).val with
  | some C => simp only [Timed.pure_steps]; generalize (n + 1) ^ 5 = A at *; generalize (n + 1) ^ 3 = B at *; omega
  | none =>
    dsimp only
    rw [Timed.bind_steps]
    have h4 := prepare_steps D P F μ noF
    have h5 := phases_steps D (prepare D P F μ noF).val z
    rw [Nat.mul_assoc] at h4 h5
    generalize (n + 1) ^ 5 = A at *; generalize (n + 1) ^ 3 = B at *; generalize (n + 1) ^ 2 * (m + 1) = E at *
    generalize (n + 1) * (m + 1) = E' at *; generalize (n + 1) ^ 2 = B' at *
    omega
theorem rounds_steps (z : Fin n) {S : ℕ} (hS : ∀ P F, (improve D z P F).steps ≤ S) : ∀ (k : ℕ) (P : St n m) (F : Fu n m), (rounds D z k P F).steps ≤ k * (S + 1)
  | 0, _, _ => Nat.zero_le _
  | k + 1, P, F => by
    have h1 := hS P F
    unfold rounds
    rw [Timed.bind_steps, op_steps, Timed.bind_steps, Nat.succ_mul]
    cases h : (improve D z P F).val with
    | none => simp only [Timed.pure_steps]; omega
    | some o =>
      cases o with
      | inr X => simp only [Timed.pure_steps]; omega
      | inl C => have h2 := rounds_steps z hS k C.1 C.2; dsimp only; omega

end EFX.K4.Run
