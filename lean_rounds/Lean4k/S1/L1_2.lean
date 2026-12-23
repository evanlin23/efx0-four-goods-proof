import Lean4k.S1.L1_1
import Mathlib.Combinatorics.Colex
/-! # Lemma 1.2 (perturbation, inside the natural numbers) and the names of the goods

New values: `w i g = N * v i g + 2 ^ (index of g)` if `v i g > 0`, and `0` otherwise, with `N = 2 ^ m` above all sums of the `2 ^ index`.
Subset sums of the valued goods become distinct (uniqueness of binary expansions), strict inequalities between old sums stay, and
`w(S) ≥ w(T)` implies `v(S) ≥ v(T)`. No limit is taken. -/
set_option autoImplicit false
open Finset
namespace EFX.K4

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

/-- **Lemma 1.2.** If the theorem holds for every `Core`, it holds when every agent is critical. -/
theorem lemma1_2
    (H : ∀ (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (I : Core A G),
      ∃ X : G → A, EFX0G I.v X)
    (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (v : A → G → ℕ)
    (h4 : AtMost4 v) (hc : Critical v) (h0 : ∀ i, ∃ g, 0 < v i g) : ∃ X : G → A, EFX0G v X := by
  obtain ⟨I, _, hI⟩ := core_of_critical A G v h4 hc h0
  obtain ⟨X, hX⟩ := H A G I
  exact ⟨X, hI X hX⟩

end EFX.K4
