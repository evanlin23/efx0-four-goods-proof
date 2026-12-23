import Lean4k.Defs
/-! # Subsets of `R_i = {a,b,c,d}`: values, cardinalities and edges in terms of the memberships of a, b, c, d -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem ne_ab (i : A) : I.a i ≠ I.b i := fun h => by have := I.hab i; rw [h] at this; omega
theorem ne_bc (i : A) : I.b i ≠ I.c i := fun h => by have := I.hbc i; rw [h] at this; omega
theorem ne_ac (i : A) : I.a i ≠ I.c i := fun h => by have := I.hab i; have := I.hbc i; rw [h] at *; omega
theorem vd_le (i : A) : I.v i (I.d i) ≤ I.v i (I.c i) := by
  by_cases h : I.d i = I.c i
  · rw [h]
  · exact (I.hcd i h).le
theorem ne_bd (i : A) : I.b i ≠ I.d i := fun h => by have := I.hbc i; have := I.vd_le i; rw [h] at *; omega
theorem ne_ad (i : A) : I.a i ≠ I.d i := fun h => by have := I.hab i; have := I.hbc i; have := I.vd_le i; rw [h] at *; omega

theorem mem_R (i : A) (g : G) : g ∈ I.R i ↔ g = I.a i ∨ g = I.b i ∨ g = I.c i ∨ g = I.d i := by simp [R]
theorem pos_iff (i : A) (g : G) : 0 < I.v i g ↔ g ∈ I.R i := by rw [I.rel, mem_R]
theorem aR (i : A) : I.a i ∈ I.R i := by simp [R]
theorem bR (i : A) : I.b i ∈ I.R i := by simp [R]
theorem cR (i : A) : I.c i ∈ I.R i := by simp [R]
theorem dR (i : A) : I.d i ∈ I.R i := by simp [R]
theorem T3_sub (i : A) : I.T3 i ⊆ I.R i := by intro g; simp only [T3, R, mem_insert, mem_singleton]; tauto
theorem K_sub (i : A) : I.K i ⊆ I.R i := by intro g; simp only [K, R, mem_insert, mem_singleton]; tauto

/-- two subsets of `R_i` are equal if they agree on a, b, c, d -/
theorem ext4 (i : A) {S T : Finset G} (hS : S ⊆ I.R i) (hT : T ⊆ I.R i) (ha : I.a i ∈ S ↔ I.a i ∈ T) (hb : I.b i ∈ S ↔ I.b i ∈ T)
    (hc : I.c i ∈ S ↔ I.c i ∈ T) (hd : I.d i ∈ S ↔ I.d i ∈ T) : S = T := by
  ext g
  constructor
  · intro h
    rcases (I.mem_R i g).1 (hS h) with rfl | rfl | rfl | rfl
    exacts [ha.1 h, hb.1 h, hc.1 h, hd.1 h]
  · intro h
    rcases (I.mem_R i g).1 (hT h) with rfl | rfl | rfl | rfl
    exacts [ha.2 h, hb.2 h, hc.2 h, hd.2 h]

theorem val_mono (i : A) {S T : Finset G} (h : S ⊆ T) : I.val i S ≤ I.val i T := sum_le_sum_of_subset h

/-- sums over subsets of `R_i`, four goods -/
theorem sum4 (i : A) (h4 : ¬ I.Rank3 i) (f : G → ℕ) {S : Finset G} (hS : S ⊆ I.R i) :
    ∑ g ∈ S, f g = (if I.a i ∈ S then f (I.a i) else 0) + (if I.b i ∈ S then f (I.b i) else 0) +
      (if I.c i ∈ S then f (I.c i) else 0) + (if I.d i ∈ S then f (I.d i) else 0) := by
  have e : ∑ g ∈ S, f g = ∑ g ∈ I.R i, if g ∈ S then f g else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hS]
  have hcd : I.c i ≠ I.d i := fun h => h4 h.symm
  rw [e, R, sum_insert (by simp [I.ne_ab, I.ne_ac, I.ne_ad]), sum_insert (by simp [I.ne_bc, I.ne_bd]),
    sum_insert (by simpa using hcd), sum_singleton]
  omega

theorem sum3 (i : A) (h3 : I.Rank3 i) (f : G → ℕ) {S : Finset G} (hS : S ⊆ I.R i) :
    ∑ g ∈ S, f g = (if I.a i ∈ S then f (I.a i) else 0) + (if I.b i ∈ S then f (I.b i) else 0) +
      (if I.c i ∈ S then f (I.c i) else 0) := by
  have e : ∑ g ∈ S, f g = ∑ g ∈ I.R i, if g ∈ S then f g else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hS]
  have hd : I.d i = I.c i := h3
  rw [e, R, hd, pair_eq_singleton, sum_insert (by simp [I.ne_ab, I.ne_ac]), sum_insert (by simp [I.ne_bc]), sum_singleton]
  omega

theorem val4 (i : A) (h4 : ¬ I.Rank3 i) {S : Finset G} (hS : S ⊆ I.R i) :
    I.val i S = (if I.a i ∈ S then I.v i (I.a i) else 0) + (if I.b i ∈ S then I.v i (I.b i) else 0) +
      (if I.c i ∈ S then I.v i (I.c i) else 0) + (if I.d i ∈ S then I.v i (I.d i) else 0) := I.sum4 i h4 _ hS
theorem val3 (i : A) (h3 : I.Rank3 i) {S : Finset G} (hS : S ⊆ I.R i) :
    I.val i S = (if I.a i ∈ S then I.v i (I.a i) else 0) + (if I.b i ∈ S then I.v i (I.b i) else 0) +
      (if I.c i ∈ S then I.v i (I.c i) else 0) := I.sum3 i h3 _ hS
theorem card4 (i : A) (h4 : ¬ I.Rank3 i) {S : Finset G} (hS : S ⊆ I.R i) :
    S.card = (if I.a i ∈ S then 1 else 0) + (if I.b i ∈ S then 1 else 0) +
      (if I.c i ∈ S then 1 else 0) + (if I.d i ∈ S then 1 else 0) := by
  rw [card_eq_sum_ones]; exact I.sum4 i h4 (fun _ => 1) hS
theorem card3 (i : A) (h3 : I.Rank3 i) {S : Finset G} (hS : S ⊆ I.R i) :
    S.card = (if I.a i ∈ S then 1 else 0) + (if I.b i ∈ S then 1 else 0) + (if I.c i ∈ S then 1 else 0) := by
  rw [card_eq_sum_ones]; exact I.sum3 i h3 (fun _ => 1) hS

/-- the numerical facts about an agent with four goods; `inj` for the comparisons that are used -/
theorem num4 (i : A) (h4 : ¬ I.Rank3 i) : 0 < I.v i (I.d i) ∧ I.v i (I.d i) < I.v i (I.c i) ∧ I.v i (I.c i) < I.v i (I.b i) ∧
    I.v i (I.b i) < I.v i (I.a i) ∧ I.v i (I.a i) < I.v i (I.b i) + I.v i (I.c i) + I.v i (I.d i) ∧
    I.v i (I.b i) ≠ I.v i (I.c i) + I.v i (I.d i) ∧ I.v i (I.a i) ≠ I.v i (I.c i) + I.v i (I.d i) ∧
    I.v i (I.a i) ≠ I.v i (I.b i) + I.v i (I.d i) ∧ I.v i (I.a i) ≠ I.v i (I.b i) + I.v i (I.c i) ∧
    I.v i (I.a i) + I.v i (I.d i) ≠ I.v i (I.b i) + I.v i (I.c i) := by
  have hcd : I.c i ≠ I.d i := fun h => h4 h.symm
  have h1 := I.hab i; have h2 := I.hbc i; have h3 := I.hcd i h4
  have h0 := (I.pos_iff i _).2 (I.dR i)
  have hc := I.crit i
  rw [sum_insert (by simp [I.ne_bc, I.ne_bd]), sum_pair hcd] at hc
  have key : ∀ S T : Finset G, S ⊆ I.R i → T ⊆ I.R i → S ≠ T → I.val i S ≠ I.val i T := fun S T hS hT hne h => hne (I.inj i S T hS hT h)
  have s : ∀ x y : G, x ∈ I.R i → y ∈ I.R i → ({x, y} : Finset G) ⊆ I.R i := by
    intro x y hx hy g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> assumption
  have s1 : ∀ x : G, x ∈ I.R i → ({x} : Finset G) ⊆ I.R i := by intro x hx g hg; simp only [mem_singleton] at hg; rwa [hg]
  have v2 : ∀ x y : G, x ≠ y → I.val i {x, y} = I.v i x + I.v i y := fun x y h => sum_pair h
  have v1 : ∀ x : G, I.val i {x} = I.v i x := fun x => sum_singleton _ _
  have k1 := key {I.b i} {I.c i, I.d i} (s1 _ (I.bR i)) (s _ _ (I.cR i) (I.dR i)) (fun h => by
    have : I.c i ∈ ({I.b i} : Finset G) := by rw [h]; simp
    simp only [mem_singleton] at this; exact I.ne_bc i this.symm)
  have k2 := key {I.a i} {I.c i, I.d i} (s1 _ (I.aR i)) (s _ _ (I.cR i) (I.dR i)) (fun h => by
    have : I.c i ∈ ({I.a i} : Finset G) := by rw [h]; simp
    simp only [mem_singleton] at this; exact I.ne_ac i this.symm)
  have k3 := key {I.a i} {I.b i, I.d i} (s1 _ (I.aR i)) (s _ _ (I.bR i) (I.dR i)) (fun h => by
    have : I.b i ∈ ({I.a i} : Finset G) := by rw [h]; simp
    simp only [mem_singleton] at this; exact I.ne_ab i this.symm)
  have k4 := key {I.a i} {I.b i, I.c i} (s1 _ (I.aR i)) (s _ _ (I.bR i) (I.cR i)) (fun h => by
    have : I.b i ∈ ({I.a i} : Finset G) := by rw [h]; simp
    simp only [mem_singleton] at this; exact I.ne_ab i this.symm)
  have k5 := key {I.a i, I.d i} {I.b i, I.c i} (s _ _ (I.aR i) (I.dR i)) (s _ _ (I.bR i) (I.cR i)) (fun h => by
    have : I.a i ∈ ({I.b i, I.c i} : Finset G) := by rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this
    exact this.elim (I.ne_ab i) (I.ne_ac i))
  rw [v1, v2 _ _ hcd] at k1 k2
  rw [v1, v2 _ _ (I.ne_bd i)] at k3
  rw [v1, v2 _ _ (I.ne_bc i)] at k4
  rw [v2 _ _ (I.ne_ad i), v2 _ _ (I.ne_bc i)] at k5
  refine ⟨h0, h3, h2, h1, by omega, k1, k2, k3, k4, k5⟩

theorem num3 (i : A) (h3 : I.Rank3 i) : 0 < I.v i (I.c i) ∧ I.v i (I.c i) < I.v i (I.b i) ∧ I.v i (I.b i) < I.v i (I.a i) ∧
    I.v i (I.a i) < I.v i (I.b i) + I.v i (I.c i) := by
  have hc := I.crit i
  have hd : I.d i = I.c i := h3
  rw [hd, pair_eq_singleton, sum_pair (I.ne_bc i)] at hc
  exact ⟨(I.pos_iff i _).2 (I.cR i), I.hbc i, I.hab i, hc⟩

/-- minimality of an edge: it is enough to remove one good -/
theorem isEdge_iff (i : A) (B T : Finset G) : I.IsEdge i B T ↔
    T ⊆ I.R i ∧ (∀ g ∈ T, g ∉ B) ∧ I.val i B < I.val i T ∧ ∀ g ∈ T, I.val i T ≤ I.val i B + I.v i g := by
  unfold IsEdge
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun g hg => (mem_sdiff.1 (h1 hg)).1, fun g hg => (mem_sdiff.1 (h1 hg)).2, h2, fun g hg => ?_⟩
    have := h3 _ (erase_ssubset hg)
    have e : I.v i g + I.val i (T.erase g) = I.val i T := add_sum_erase T _ hg
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun g hg => mem_sdiff.2 ⟨h1 hg, h2 g hg⟩, h3, fun T' hT' => ?_⟩
    obtain ⟨g, hg, hg'⟩ := exists_of_ssubset hT'
    have h5 : T' ⊆ T.erase g := fun x hx => mem_erase.2 ⟨fun h => hg' (h ▸ hx), hT'.1 hx⟩
    have := I.val_mono i h5
    have e : I.v i g + I.val i (T.erase g) = I.val i T := add_sum_erase T _ hg
    have := h4 g hg
    omega

/-- a statement about the goods of a subset of `R_i` -/
theorem all4 (i : A) {T : Finset G} (hT : T ⊆ I.R i) (p : G → Prop) : (∀ g ∈ T, p g) ↔
    (I.a i ∈ T → p (I.a i)) ∧ (I.b i ∈ T → p (I.b i)) ∧ (I.c i ∈ T → p (I.c i)) ∧ (I.d i ∈ T → p (I.d i)) := by
  constructor
  · intro h; exact ⟨h _, h _, h _, h _⟩
  · rintro ⟨h1, h2, h3, h4⟩ g hg
    rcases (I.mem_R i g).1 (hT hg) with rfl | rfl | rfl | rfl
    exacts [h1 hg, h2 hg, h3 hg, h4 hg]

theorem nes4 (i : A) (h4 : ¬ I.Rank3 i) : I.a i ≠ I.b i ∧ I.a i ≠ I.c i ∧ I.a i ≠ I.d i ∧ I.b i ≠ I.c i ∧ I.b i ≠ I.d i ∧ I.c i ≠ I.d i ∧
    I.b i ≠ I.a i ∧ I.c i ≠ I.a i ∧ I.d i ≠ I.a i ∧ I.c i ≠ I.b i ∧ I.d i ≠ I.b i ∧ I.d i ≠ I.c i :=
  ⟨I.ne_ab i, I.ne_ac i, I.ne_ad i, I.ne_bc i, I.ne_bd i, fun h => h4 h.symm, (I.ne_ab i).symm, (I.ne_ac i).symm, (I.ne_ad i).symm,
    (I.ne_bc i).symm, (I.ne_bd i).symm, h4⟩

theorem edge_mem (i : A) {B T : Finset G} (hT : T ⊆ I.R i) : I.IsEdge i B T ↔
    (I.a i ∈ T → I.a i ∉ B) ∧ (I.b i ∈ T → I.b i ∉ B) ∧ (I.c i ∈ T → I.c i ∉ B) ∧ (I.d i ∈ T → I.d i ∉ B) ∧
    I.val i B < I.val i T ∧ (I.a i ∈ T → I.val i T ≤ I.val i B + I.v i (I.a i)) ∧ (I.b i ∈ T → I.val i T ≤ I.val i B + I.v i (I.b i)) ∧
    (I.c i ∈ T → I.val i T ≤ I.val i B + I.v i (I.c i)) ∧ (I.d i ∈ T → I.val i T ≤ I.val i B + I.v i (I.d i)) := by
  rw [isEdge_iff, I.all4 i hT, I.all4 i hT]; tauto

theorem edge_sub (i : A) {B T : Finset G} (h : I.IsEdge i B T) : T ⊆ I.R i := fun _ hg => (mem_sdiff.1 (h.1 hg)).1
theorem edge_disj (i : A) {B T : Finset G} (h : I.IsEdge i B T) : Disjoint T B :=
  disjoint_left.2 fun _ hg => (mem_sdiff.1 (h.1 hg)).2

theorem safe_iff (i : A) {B : Finset G} (hB : B ⊆ I.R i) : I.AbsSafe i B ↔ I.val i (I.R i) ≤ 2 * I.val i B := by
  have : I.val i (I.R i \ B) + I.val i B = I.val i (I.R i) := sum_sdiff hB
  unfold AbsSafe; omega

theorem sub2 (i : A) {x y : G} (hx : x ∈ I.R i) (hy : y ∈ I.R i) : ({x, y} : Finset G) ⊆ I.R i := by
  intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> assumption
theorem sub1 (i : A) {x : G} (hx : x ∈ I.R i) : ({x} : Finset G) ⊆ I.R i := by
  intro g hg; simp only [mem_singleton] at hg; rwa [hg]

/-- admissible bases are sets of valued goods -/
theorem adm_sub (i : A) {B : Finset G} (h : I.Adm i B) : B ⊆ I.R i := by
  rcases h with rfl | ⟨g, hg, rfl⟩ | h | h | ⟨_, rfl⟩ | ⟨_, rfl⟩
  exacts [empty_subset _, I.sub1 i hg, h.1, h.1.trans (I.T3_sub i), I.K_sub i, I.sub2 i (I.aR i) (I.dR i)]

theorem eq4 (i : A) {S T : Finset G} (hS : S ⊆ I.R i) (hT : T ⊆ I.R i) : S = T ↔ ((I.a i ∈ S ↔ I.a i ∈ T) ∧ (I.b i ∈ S ↔ I.b i ∈ T) ∧
    (I.c i ∈ S ↔ I.c i ∈ T) ∧ (I.d i ∈ S ↔ I.d i ∈ T)) :=
  ⟨by rintro rfl; simp, fun h => I.ext4 i hS hT h.1 h.2.1 h.2.2.1 h.2.2.2⟩

theorem subT3_iff (i : A) {S : Finset G} (hS : S ⊆ I.R i) : S ⊆ I.T3 i ↔ I.a i ∉ S := by
  constructor
  · intro h ha
    have := h ha
    simp only [T3, mem_insert, mem_singleton] at this
    rcases this with h | h | h
    exacts [I.ne_ab i h, I.ne_ac i h, I.ne_ad i h]
  · intro ha g hg
    rcases (I.mem_R i g).1 (hS hg) with rfl | rfl | rfl | rfl
    · exact absurd hg ha
    all_goals simp [T3]

theorem locked4 (i : A) (h : I.Locked i) : ¬ I.Rank3 i := h.1

end Core
end EFX.K4
