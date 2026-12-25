import Lean4k.Reduction.Core
import Mathlib.Combinatorics.Colex
/-!
# Reduction: critical agents and different subset sums

An agent that is not critical takes at most one good and leaves (`reduce_step`, `exists_step`). Then the values are changed so that different
sets of valued goods have different values (`core_of_critical`): `w i g = N * v i g + 2 ^ (index of g)` if `v i g > 0`, and `0` otherwise, with
`N = 2 ^ m`. Strict inequalities between old sums stay. No limit is taken.
-/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- every agent is critical: no good is worth at least all the other goods together -/
def Critical {A G : Type} [Fintype G] [DecidableEq G] (v : A → G → ℕ) : Prop :=
  ∀ i g, 0 < v i g → v i g < ∑ h ∈ univ.erase g, v i h

/-- at most four goods have positive value -/
def AtMost4 {A G : Type} [Fintype G] (v : A → G → ℕ) : Prop := ∀ i, (univ.filter fun g => 0 < v i g).card ≤ 4

/-- one step of the reduction: agent `i₀` takes `M` (at most one good) and values the rest at most as much -/
theorem reduce_step {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (v : A → G → ℕ) (i₀ : A) (M : Finset G)
    (hM : M.card ≤ 1) (hv : ∑ g ∈ univ \ M, v i₀ g ≤ ∑ g ∈ M, v i₀ g)
    (X' : {g // g ∉ M} → {j // j ≠ i₀}) (hX' : EFX0G (fun (i : {j // j ≠ i₀}) (g : {g // g ∉ M}) => v i g) X') :
    ∃ X : G → A, EFX0G v X ∧ ∀ g (h : g ∉ M), X g = X' ⟨g, h⟩ := by
  let X : G → A := fun g => if h : g ∈ M then i₀ else X' ⟨g, h⟩
  have hX1 : ∀ g ∈ M, X g = i₀ := fun g h => dif_pos h
  have hX2 : ∀ g (h : g ∉ M), X g = X' ⟨g, h⟩ := fun g h => dif_neg h
  have hX0 : ∀ g, X g = i₀ ↔ g ∈ M := by
    intro g
    by_cases h : g ∈ M
    · simp [h, hX1 g h]
    · rw [hX2 g h]; simp [h, (X' ⟨g, h⟩).2]
  have hf0 : (univ.filter fun g => X g = i₀) = M := by ext g; simp [hX0]
  have hfj : ∀ j : {j // j ≠ i₀}, (univ.filter fun g => X g = j) = (univ.filter fun g => X' g = j).map (Function.Embedding.subtype _) := by
    intro j; ext g
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · intro h
      have hg : g ∉ M := fun hg => j.2 (h.symm.trans (hX1 g hg))
      exact ⟨hg, Subtype.ext ((hX2 g hg).symm.trans h)⟩
    · rintro ⟨hg, h⟩; rw [hX2 g hg, h]
  refine ⟨X, fun i j hij h hh => ?_, hX2⟩
  by_cases hi : i = i₀
  · subst hi
    rw [hf0]
    refine le_trans (sum_le_sum_of_subset fun g hg => ?_) hv
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hg
    exact mem_sdiff.2 ⟨mem_univ _, fun hgM => hij ((hX1 g hgM).symm.trans hg.2)⟩
  · by_cases hj : j = i₀
    · subst hj
      have : (univ.filter fun g => X g = j).erase h = ∅ := by
        rw [← card_eq_zero, card_erase_of_mem (by simp [hh]), hf0]; omega
      rw [this]; simp
    · have hhM : h ∉ M := fun h' => hj (hh.symm.trans (hX1 h h'))
      have := hX' ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Subtype.val e)) ⟨h, hhM⟩ (Subtype.ext ((hX2 h hhM).symm.trans hh))
      rw [hfj ⟨i, hi⟩, hfj ⟨j, hj⟩, sum_map]
      have he : ((univ.filter fun g => X' g = ⟨j, hj⟩).map (Function.Embedding.subtype _)).erase h =
          ((univ.filter fun g => X' g = ⟨j, hj⟩).erase ⟨h, hhM⟩).map (Function.Embedding.subtype _) := by
        rw [map_erase]; rfl
      rw [he, sum_map]
      exact this

/-- if not every agent is critical and values some good, there is an agent that can be served and deleted -/
theorem exists_step {A G : Type} [Fintype G] [DecidableEq G] (v : A → G → ℕ) (hc : ¬ (Critical v ∧ ∀ i, ∃ g, 0 < v i g)) :
    ∃ (i₀ : A) (M : Finset G), M.card ≤ 1 ∧ ∑ g ∈ univ \ M, v i₀ g ≤ ∑ g ∈ M, v i₀ g := by
  by_cases h : ∀ i, ∃ g, 0 < v i g
  · have hc' : ¬ Critical v := fun h' => hc ⟨h', h⟩
    unfold Critical at hc'
    push Not at hc'
    obtain ⟨i, g, _, hg⟩ := hc'
    refine ⟨i, {g}, by simp, ?_⟩
    rw [sum_singleton, sdiff_singleton_eq_erase]; exact hg
  · push Not at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, ∅, by simp, ?_⟩
    rw [sum_eq_zero fun g _ => Nat.le_zero.1 (hi g)]; exact Nat.zero_le _

/-- three or four goods with different values, in decreasing order (`d = c` if there are three) -/
theorem exists_names {G : Type} [DecidableEq G] (w : G → ℕ) (R : Finset G) (hinj : ∀ x ∈ R, ∀ y ∈ R, w x = w y → x = y)
    (h3 : 3 ≤ R.card) (h4 : R.card ≤ 4) :
    ∃ a b c d, R = {a, b, c, d} ∧ w b < w a ∧ w c < w b ∧ (d ≠ c → w d < w c) := by
  have pick : ∀ S ⊆ R, S.Nonempty → ∃ x ∈ S, ∀ y ∈ S.erase x, w y < w x := by
    intro S hS hne
    obtain ⟨x, hx, hm⟩ := exists_max_image S w hne
    refine ⟨x, hx, fun y hy => lt_of_le_of_ne (hm y (mem_of_mem_erase hy)) fun e => ?_⟩
    exact (mem_erase.1 hy).1 (hinj y (hS (mem_of_mem_erase hy)) x (hS hx) e)
  obtain ⟨a, ha, ha'⟩ := pick R (subset_refl _) (card_pos.1 (by omega))
  have c1 := card_erase_of_mem ha
  have s1 : R.erase a ⊆ R := erase_subset _ _
  obtain ⟨b, hb, hb'⟩ := pick (R.erase a) s1 (card_pos.1 (by omega))
  have c2 := card_erase_of_mem hb
  have s2 : (R.erase a).erase b ⊆ R := (erase_subset _ _).trans s1
  obtain ⟨c, hc, hc'⟩ := pick ((R.erase a).erase b) s2 (card_pos.1 (by omega))
  have c3 := card_erase_of_mem hc
  have e : R = insert a (insert b (insert c (((R.erase a).erase b).erase c))) := by
    rw [insert_erase hc, insert_erase hb, insert_erase ha]
  rcases Nat.lt_or_ge ((((R.erase a).erase b).erase c)).card 1 with h0 | h0
  · refine ⟨a, b, c, c, ?_, ha' b hb, hb' c hc, fun h => absurd rfl h⟩
    rw [e, card_eq_zero.1 (by omega : ((((R.erase a).erase b).erase c)).card = 0)]
    simp
  · obtain ⟨d, hd⟩ := card_eq_one.1 (by omega : ((((R.erase a).erase b).erase c)).card = 1)
    exact ⟨a, b, c, d, by rw [e, hd], ha' b hb, hb' c hc, fun _ => hc' d (by rw [hd]; exact mem_singleton_self d)⟩

/-- the perturbed instance: a `Core` with the same agents and goods. Strict inequalities between old subset sums stay, and an EFX₀
allocation for the new values is one for the old values. -/
theorem core_of_critical (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (v : A → G → ℕ)
    (h4 : AtMost4 v) (hc : Critical v) (h0 : ∀ i, ∃ g, 0 < v i g) : ∃ I : Core A G,
      (∀ i (S T : Finset G), ∑ g ∈ S, v i g < ∑ g ∈ T, v i g → ∑ g ∈ S, I.v i g < ∑ g ∈ T, I.v i g) ∧
      ∀ X : G → A, EFX0G I.v X → EFX0G v X := by
  classical
  let idx : G ↪ ℕ := (Fintype.equivFin G).toEmbedding.trans Fin.valEmbedding
  let ε : G → ℕ := fun g => 2 ^ idx g
  let N : ℕ := 2 ^ Fintype.card G
  have hidx : ∀ g, idx g < Fintype.card G := fun g => ((Fintype.equivFin G) g).2
  have hε : ∀ S : Finset G, ∑ g ∈ S, ε g = ∑ k ∈ S.map idx, 2 ^ k := fun S => by rw [sum_map]
  have hεN : ∀ S : Finset G, ∑ g ∈ S, ε g < N := by
    intro S; rw [hε]
    refine Nat.geomSum_lt (le_refl 2) fun k hk => ?_
    obtain ⟨g, _, rfl⟩ := mem_map.1 hk; exact hidx g
  have hεinj : ∀ S T : Finset G, ∑ g ∈ S, ε g = ∑ g ∈ T, ε g → S = T := by
    intro S T h
    rw [hε, hε] at h
    exact map_injective idx (Finset.geomSum_injective (le_refl 2) h)
  let R : A → Finset G := fun i => univ.filter fun g => 0 < v i g
  have hR : ∀ i g, g ∈ R i ↔ 0 < v i g := fun i g => by simp [R]
  let w : A → G → ℕ := fun i g => if 0 < v i g then N * v i g + ε g else 0
  have hw : ∀ i (S : Finset G), ∑ g ∈ S, w i g = N * ∑ g ∈ S, v i g + ∑ g ∈ S.filter (fun g => 0 < v i g), ε g := by
    intro i S
    rw [mul_sum, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    simp only [w]
    split_ifs with h
    · rfl
    · have : v i g = 0 := by omega
      rw [this]; simp
  have hwpos : ∀ i g, 0 < w i g ↔ 0 < v i g := by
    intro i g
    simp only [w]
    split_ifs with h
    · have : 0 < ε g := Nat.two_pow_pos _
      constructor
      · intro _; exact h
      · intro _; omega
    · simp only [lt_irrefl, false_iff]; exact h
  have hwinj : ∀ i (S T : Finset G), S ⊆ R i → T ⊆ R i → ∑ g ∈ S, w i g = ∑ g ∈ T, w i g → S = T := by
    intro i S T hS hT h
    have fS : S.filter (fun g => 0 < v i g) = S := filter_true_of_mem fun g hg => (hR i g).1 (hS hg)
    have fT : T.filter (fun g => 0 < v i g) = T := filter_true_of_mem fun g hg => (hR i g).1 (hT hg)
    rw [hw, hw, fS, fT] at h
    refine hεinj S T ?_
    have h1 := congrArg (· % N) h
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (hεN S), Nat.mod_eq_of_lt (hεN T)] using h1
  -- sums over all goods are sums over R
  have herase : ∀ i g, ∑ h ∈ univ.erase g, v i h = ∑ h ∈ (R i).erase g, v i h := by
    intro i g
    refine (sum_subset (erase_subset_erase _ (subset_univ _)) fun x hx hx' => ?_).symm
    by_contra hne
    exact hx' (mem_erase.2 ⟨(mem_erase.1 hx).1, (hR i x).2 (by omega)⟩)
  have hcrit : ∀ i g, g ∈ R i → v i g < ∑ h ∈ (R i).erase g, v i h := fun i g hg => by
    rw [← herase]; exact hc i g ((hR i g).1 hg)
  -- at least three goods
  have hR3 : ∀ i, 3 ≤ (R i).card := by
    intro i
    obtain ⟨g0, hg0⟩ := h0 i
    obtain ⟨g, hg, hmax⟩ := exists_max_image (R i) (v i) ⟨g0, (hR i g0).2 hg0⟩
    by_contra hlt
    have h1 := hcrit i g hg
    have h2 : ∑ h ∈ (R i).erase g, v i h ≤ ((R i).erase g).card * v i g := by
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun x hx => hmax x (mem_of_mem_erase hx)
    rw [card_erase_of_mem hg] at h2
    have h3 : ((R i).card - 1) * v i g ≤ 1 * v i g := Nat.mul_le_mul_right _ (by omega)
    omega
  have hnames : ∀ i, ∃ a b c d, R i = {a, b, c, d} ∧ w i b < w i a ∧ w i c < w i b ∧ (d ≠ c → w i d < w i c) := by
    intro i
    refine exists_names (w i) (R i) (fun x hx y hy h => ?_) (hR3 i) (h4 i)
    have := hwinj i {x} {y} (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy) (by simpa using h)
    exact singleton_injective this
  choose a b c d hRn hab hbc hcd using hnames
  let I : Core A G :=
    { v := w, a := a, b := b, c := c, d := d
      rel := fun i g => by rw [hwpos, ← hR, hRn]; simp
      hab := hab, hbc := hbc, hcd := hcd
      crit := fun i => by
        have haR : a i ∈ R i := by rw [hRn]; simp
        have h1 := hcrit i (a i) haR
        have hsub : (R i).erase (a i) ⊆ {b i, c i, d i} := by
          intro g hg
          obtain ⟨hne, hg⟩ := mem_erase.1 hg
          rw [hRn, mem_insert] at hg
          exact hg.resolve_left hne
        have h2 := h1.trans_le (sum_le_sum_of_subset (f := v i) hsub)
        rw [hw]
        have h3 : w i (a i) = N * v i (a i) + ε (a i) := if_pos ((hR i _).1 haR)
        have h5 : ε (a i) < N := by simpa using hεN {a i}
        have h6 : N * (v i (a i) + 1) ≤ N * ∑ g ∈ {b i, c i, d i}, v i g := Nat.mul_le_mul_left _ h2
        rw [h3]
        rw [mul_add, mul_one] at h6
        omega
      inj := fun i S T hS hT h => hwinj i S T (by rw [hRn]; exact hS) (by rw [hRn]; exact hT) h }
  refine ⟨I, fun i S T hST => ?_, fun X hX i j hij h hh => ?_⟩
  · show ∑ g ∈ S, w i g < ∑ g ∈ T, w i g
    rw [hw, hw]
    have h2 := hεN (S.filter fun g => 0 < v i g)
    have h3 := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hST)
    rw [Nat.succ_eq_add_one, mul_add, mul_one] at h3
    omega
  have h1 : ∑ g ∈ (univ.filter fun g => X g = j).erase h, w i g ≤ ∑ g ∈ univ.filter (fun g => X g = i), w i g := hX i j hij h hh
  rw [hw, hw] at h1
  have h2 := hεN ((univ.filter fun g => X g = i).filter fun g => 0 < v i g)
  by_contra hcon
  push Not at hcon
  have h3 := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hcon)
  rw [Nat.succ_eq_add_one, mul_add, mul_one] at h3
  omega

/-- `J` is a reduced form of the instance `v`. Its agents and goods are agents and goods of `v` (by `ea`, `eg`), strict comparisons
between sums of values stay, and every EFX₀ allocation `X` of `J` extends to one of `v`. -/
structure Reduced {A G A' G' : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Fintype A'] [DecidableEq A']
    [Fintype G'] [DecidableEq G'] (v : A → G → ℕ) (J : Core A' G') (ea : A' ↪ A) (eg : G' ↪ G) : Prop where
  order : ∀ i (S T : Finset G'), ∑ g ∈ S, v (ea i) (eg g) < ∑ g ∈ T, v (ea i) (eg g) → ∑ g ∈ S, J.v i g < ∑ g ∈ T, J.v i g
  back : ∀ X : G' → A', EFX0G J.v X → ∃ Y : G → A, EFX0G v Y ∧ ∀ g, Y (eg g) = ea (X g)

/-- **the reduction**. If all agents are deleted, the core has no agents and no goods. -/
theorem reduce (n : ℕ) : ∀ (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (v : A → G → ℕ),
    Fintype.card A = n → AtMost4 v → ∃ (A' G' : Type) (_ : Fintype A') (_ : DecidableEq A') (_ : Fintype G') (_ : DecidableEq G')
      (J : Core A' G') (ea : A' ↪ A) (eg : G' ↪ G), Reduced v J ea eg ∧ (Nonempty A' ∨ IsEmpty G') := by
  induction n with
  | zero =>
    intro A G _ _ _ _ _ v hn _
    have := Fintype.card_pos (α := A); omega
  | succ n ih =>
    intro A G _ _ _ _ _ v hn h4
    by_cases hc : Critical v ∧ ∀ i, ∃ g, 0 < v i g
    · obtain ⟨J, h1, h2⟩ := core_of_critical A G v h4 hc.1 hc.2
      exact ⟨A, G, _, _, _, _, J, .refl A, .refl G, ⟨h1, fun X hX => ⟨X, h2 X hX, fun _ => rfl⟩⟩, Or.inl inferInstance⟩
    obtain ⟨i₀, M, hM, hv⟩ := exists_step v hc
    by_cases hA : Nonempty {j // j ≠ i₀}
    · have hcard : Fintype.card {j // j ≠ i₀} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      obtain ⟨A', G', i1, i2, i3, i4, J, ea, eg, hJ, hne⟩ := ih {j // j ≠ i₀} {g // g ∉ M} (fun i g => v i g) hcard (fun i => by
        refine le_trans ?_ (h4 i)
        rw [← card_map (Function.Embedding.subtype _)]
        refine card_le_card fun g hg => ?_
        simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype] at hg ⊢
        obtain ⟨x, hx, rfl⟩ := hg; exact hx)
      refine ⟨A', G', i1, i2, i3, i4, J, ea.trans (.subtype _), eg.trans (.subtype _), ⟨hJ.order, fun X hX => ?_⟩, hne⟩
      obtain ⟨Y', hY', hE⟩ := hJ.back X hX
      obtain ⟨Y, hY, hE'⟩ := reduce_step v i₀ M hM hv Y' hY'
      refine ⟨Y, hY, fun g => ?_⟩
      show Y (eg g).1 = (ea (X g)).1
      rw [hE' _ (eg g).2, ← hE g]
    · have he : ∀ x : A, x = i₀ := fun x => by by_contra h; exact hA ⟨x, h⟩
      let J : Core Empty Empty :=
        ⟨Empty.elim, Empty.elim, Empty.elim, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
          fun i => i.elim, fun i => i.elim⟩
      refine ⟨Empty, Empty, inferInstance, inferInstance, inferInstance, inferInstance, J, .ofIsEmpty, .ofIsEmpty,
        ⟨fun i => i.elim, fun X _ => ⟨fun _ => i₀, fun i j hij => ?_, fun g => g.elim⟩⟩, Or.inr inferInstance⟩
      exact absurd ((he i).trans (he j).symm) hij

end EFX.K4
