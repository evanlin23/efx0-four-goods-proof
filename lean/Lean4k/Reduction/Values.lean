import Lean4k.Reduction.Core
import Lean4k.ModelReal
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.MonoidLocalization.Order
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! # Reduction: from values in an ordered type to natural numbers

`exists_nat_values`: finitely many nonnegative values in a linearly ordered cancellative commutative monoid can be replaced by natural
numbers such that every comparison of two subset sums keeps its answer. EFX₀ and the number of relevant goods only depend on these
answers. The core is `exists_pos_functional`: finitely many positive vectors of an ordered rational vector space are all positive under
one linear functional with rational values. -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- if `b i > 0` for finitely many `i`, then `e * c i < b i` holds for all of them as soon as `e > 0` is small enough -/
theorem exists_small {ι : Type*} (s : Finset ι) (b c : ι → ℚ) (hb : ∀ i ∈ s, 0 < b i) :
    ∃ ε > 0, ∀ e > 0, e ≤ ε → ∀ i ∈ s, e * c i < b i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    rw [forall_mem_insert] at hb
    obtain ⟨ε, h0, h⟩ := ih hb.2
    have hc : 0 < |c a| + 1 := by positivity
    refine ⟨min ε (b a / (|c a| + 1)), lt_min h0 (div_pos hb.1 hc), fun e he hle => ?_⟩
    rw [le_min_iff, le_div_iff₀ hc] at hle
    exact forall_mem_insert _ _ _ |>.2 ⟨by nlinarith [le_abs_self (c a)], h e he hle.1⟩

/-- finitely many positive vectors of an ordered rational vector space are all positive under one rational linear functional -/
theorem exists_pos_functional {ι M : Type*} [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] [Module ℚ M]
    [IsStrictOrderedModule ℚ M] (s : Finset ι) : ∀ x : ι → M, (∀ i ∈ s, 0 < x i) → ∃ f : M →ₗ[ℚ] ℚ, ∀ i ∈ s, 0 < f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ => ⟨0, by simp⟩
  | insert a s _ ih =>
    intro x hx
    rw [forall_mem_insert] at hx
    obtain ⟨f, hf⟩ := ih x hx.2
    rcases lt_or_ge 0 (f (x a)) with ha | ha
    · exact ⟨f, forall_mem_insert _ _ _ |>.2 ⟨ha, hf⟩⟩
    -- it is enough to find `h` that vanishes at `x a` and is positive at the other vectors
    obtain ⟨h, h0, hs⟩ : ∃ h : M →ₗ[ℚ] ℚ, h (x a) = 0 ∧ ∀ i ∈ s, 0 < h (x i) := by
      rcases ha.eq_or_lt with ha | ha
      · exact ⟨f, ha, hf⟩
      · obtain ⟨k, hk⟩ := ih (fun i => x i + (f (x i) / -f (x a)) • x a) fun i hi =>
          add_pos (hx.2 i hi) (smul_pos (div_pos (hf i hi) (neg_pos.2 ha)) hx.1)
        refine ⟨k - (k (x a) / f (x a)) • f, by simp [ha.ne], fun i hi => (hk i hi).trans_eq ?_⟩
        simp only [map_add, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        field_simp [ha.ne]
        ring
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℚ hx.1.ne'
    obtain ⟨ε, he, hε⟩ := exists_small s (fun i => h (x i)) (fun i => -g (x i)) hs
    refine ⟨h + ε • g, forall_mem_insert _ _ _ |>.2 ⟨by simpa [h0, hg] using he, fun i hi => ?_⟩⟩
    have := hε ε he le_rfl i hi
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith

/-- finitely many nonnegative rational numbers become natural numbers after multiplication by one positive number -/
theorem exists_common_denominator {G : Type*} [Fintype G] (q : G → ℚ) (hq : ∀ g, 0 ≤ q g) :
    ∃ (N : ℚ) (w : G → ℕ), 0 < N ∧ ∀ g, (w g : ℚ) = N * q g := by
  classical
  refine ⟨∏ g, ((q g).den : ℚ), fun g => (q g).num.toNat * ∏ h ∈ univ.erase g, (q h).den, ?_, fun g => ?_⟩
  · exact prod_pos fun g _ => by exact_mod_cast (q g).den_pos
  · have h1 : (((q g).num.toNat : ℕ) : ℚ) = (q g).num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 (hq g))
    rw [← mul_prod_erase univ _ (mem_univ g), Nat.cast_mul, Nat.cast_prod, h1, mul_right_comm, Rat.den_mul_eq_num]

/-! ### For natural-number values the model with ordered values is the model of `Model.lean` -/

/-- both models give a bundle the same value -/
theorem bundleVal_nat (I : Inst) (X : I.Alloc) (i j : Fin I.n) :
    I.bundleVal X i j none = ∑ g ∈ RInst.bundle ⟨I.n, I.m, I.v⟩ X j, I.v i g ∧
      ∀ g, I.bundleVal X i j (some g) = ∑ h ∈ (RInst.bundle ⟨I.n, I.m, I.v⟩ X j).erase g, I.v i h := by
  simp only [Inst.bundleVal, finSum_eq, ← sum_filter, RInst.bundle]
  refine ⟨by simp, fun g => sum_congr (Finset.ext fun h => ?_) fun _ _ => rfl⟩
  simp [and_comm, eq_comm]

/-- both models have the same EFX₀ allocations -/
theorem efx0_nat (I : Inst) (X : I.Alloc) : RInst.EFX0 ⟨I.n, I.m, I.v⟩ X ↔ I.EFX0 X := by
  simp only [RInst.EFX0, RInst.value, Inst.EFX0, (bundleVal_nat I X _ _).1, (bundleVal_nat I X _ _).2]

/-- both models count the same relevant goods -/
theorem numRelevant_nat (I : Inst) (i : Fin I.n) : RInst.numRelevant ⟨I.n, I.m, I.v⟩ i = numRelevant I i := by
  simp only [numRelevant, finSum_eq, RInst.numRelevant, card_filter]

/-! ### Values in an ordered type -/

section Values
variable {V : Type*} [AddCommMonoid V] [LinearOrder V] [IsOrderedCancelAddMonoid V]

variable (V) in
/-- `V` embeds, with its addition and its order, into an ordered rational vector space: first add the differences, then the fractions -/
theorem exists_embedding : ∃ e : V →+ DivisibleHull (Algebra.GrothendieckAddGroup V), ∀ a b, e a < e b ↔ a < b := by
  refine ⟨(DivisibleHull.coeAddMonoidHom _).comp (Algebra.GrothendieckAddGroup.of (M := V)), fun a b => ?_⟩
  exact (DivisibleHull.mk_lt_mk.trans (by simp; rfl)).trans (AddLocalization.mkOrderEmbedding (0 : (⊤ : AddSubmonoid V))).lt_iff_lt

/-- **Natural-number values.** Finitely many nonnegative values in a linearly ordered cancellative commutative monoid can be replaced by
natural numbers such that every comparison of two subset sums keeps its answer. -/
theorem exists_nat_values {G : Type*} [Fintype G] (v : G → V) (hv : ∀ g, 0 ≤ v g) :
    ∃ w : G → ℕ, ∀ S T : Finset G, ∑ g ∈ S, w g ≤ ∑ g ∈ T, w g ↔ ∑ g ∈ S, v g ≤ ∑ g ∈ T, v g := by
  classical
  obtain ⟨e, he⟩ := exists_embedding V
  -- one functional `f` that is positive at all positive differences of two subset sums
  obtain ⟨f, hf⟩ := exists_pos_functional (univ.filter fun p : Finset G × Finset G => ∑ g ∈ p.1, v g < ∑ g ∈ p.2, v g)
    (fun p => e (∑ g ∈ p.2, v g) - e (∑ g ∈ p.1, v g)) fun p hp => sub_pos.2 ((he _ _).2 (mem_filter.1 hp).2)
  have hlt : ∀ S T : Finset G, ∑ g ∈ S, v g < ∑ g ∈ T, v g → ∑ g ∈ S, f (e (v g)) < ∑ g ∈ T, f (e (v g)) := fun S T h => by
    simpa only [map_sub, map_sum, sub_pos] using hf (S, T) (mem_filter.2 ⟨mem_univ _, h⟩)
  have h0 : ∀ g, 0 ≤ f (e (v g)) := fun g => (hv g).eq_or_lt.elim (fun h => by simp [← h])
    fun h => by simpa using (hlt ∅ {g} (by simpa using h)).le
  obtain ⟨N, w, hN, hw⟩ := exists_common_denominator _ h0
  have hsum : ∀ S : Finset G, ((∑ g ∈ S, w g : ℕ) : ℚ) = N * f (e (∑ g ∈ S, v g)) := fun S => by
    simp only [Nat.cast_sum, hw, ← mul_sum, map_sum]
  refine ⟨w, fun S T => ?_⟩
  rw [← Nat.cast_le (α := ℚ), hsum, hsum, mul_le_mul_iff_right₀ hN]
  refine ⟨fun h => not_lt.1 fun hTS => h.not_gt ?_, fun h => h.eq_or_lt.elim (fun h => by rw [h]) fun h => ?_⟩
  · simpa only [map_sum] using hlt T S hTS
  · simpa only [map_sum] using (hlt S T h).le

/-- the same for all agents of an instance: natural-number values with the same relevant goods and the same EFX₀ allocations -/
theorem exists_nat_instance (I : RInst V) (hv : ∀ i g, 0 ≤ I.v i g) :
    ∃ w : Fin I.n → Fin I.m → ℕ, (∀ i, numRelevant ⟨I.n, I.m, w⟩ i = I.numRelevant i) ∧
      ∀ X : I.Alloc, Inst.EFX0 ⟨I.n, I.m, w⟩ X ↔ I.EFX0 X := by
  choose w hw using fun i => exists_nat_values (I.v i) (hv i)
  have hpos : ∀ i g, 0 < w i g ↔ 0 < I.v i g := fun i g => by simpa [Nat.pos_iff_ne_zero] using not_congr (hw i {g} ∅)
  refine ⟨w, fun i => ?_, fun X => ?_⟩
  · simp only [← numRelevant_nat, RInst.numRelevant, hpos]
  · simp only [← efx0_nat, RInst.EFX0, RInst.value, hw, RInst.bundle]

end Values
end EFX.K4
