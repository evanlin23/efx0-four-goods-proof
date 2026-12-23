import Lean4k.S3.L3_0
/-! # The key takes few values: bounds for Φ, Σ, |C|, Λ and an encoding of the key as a natural number -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- the place of `(c, l)` with `c ≤ l < n` if `c` goes up and `l` goes down -/
def plat (n c l : ℕ) : ℕ := ∑ j ∈ range c, (n - j) + (n - 1 - l)

theorem plat_lt (n c l : ℕ) (h : c ≤ l) (hl : l < n) : plat n c l < n * (n + 1) / 2 := by
  have h1 : ∑ j ∈ range (c + 1), (n - j) ≤ ∑ j ∈ range (n + 1), (n - j) :=
    sum_le_sum_of_subset (range_subset_range.2 (by omega))
  have h2 : ∑ j ∈ range (n + 1), (n - j) = ∑ j ∈ range (n + 1), j := by
    have := sum_range_reflect (fun j => j) (n + 1)
    rw [← this]
    exact sum_congr rfl fun j _ => by simp
  rw [h2, sum_range_id, sum_range_succ] at h1
  have h3 : (n + 1) * (n + 1 - 1) / 2 = n * (n + 1) / 2 := by rw [Nat.add_sub_cancel, Nat.mul_comm]
  unfold plat; omega

theorem plat_mono (n c l c' l' : ℕ) (h : c < c' ∨ (c = c' ∧ l' < l)) (hc : c ≤ l) (hl : l < n) : plat n c l < plat n c' l' := by
  unfold plat
  rcases h with h | ⟨rfl, h⟩
  · have h1 : ∑ j ∈ range (c + 1), (n - j) ≤ ∑ j ∈ range c', (n - j) := sum_le_sum_of_subset (range_subset_range.2 (by omega))
    rw [sum_range_succ] at h1; omega
  · omega

/-- numbers `s < N` and `p < M` in one number, `s` first -/
theorem pair_lt {s s' p p' M : ℕ} (hp : p < M) (h : s < s' ∨ (s = s' ∧ p < p')) : s * M + p < s' * M + p' := by
  rcases h with h | ⟨rfl, h⟩
  · have : (s + 1) * M ≤ s' * M := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, one_mul] at this; omega
  · omega

theorem pair_bound {s p N M : ℕ} (hs : s < N) (hp : p < M) : s * M + p < N * M := by
  have : (s + 1) * M ≤ N * M := Nat.mul_le_mul_right _ hs
  rw [Nat.add_mul, one_mul] at this; omega

variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem Phi_bound (P : State A G) : I.Phi P < Fintype.card A + 1 := Nat.lt_succ_of_le (card_le_univ _)

/-- commits belong to lazy agents -/
theorem nC_le (P : State A G) (C : A → Option A) (hC : I.CSys P C) : nC C ≤ I.Lam P := by
  unfold nC Lam
  refine card_le_card fun u hu => ?_
  simp only [mem_filter, mem_univ, true_and] at hu ⊢
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hu
  exact (hC.com u x hx).1

/-- if there is a lazy agent then the holder of its top is not lazy -/
theorem Lam_lt [Nonempty A] (P : State A G) (hP : I.TT P) : I.Lam P < Fintype.card A := by
  classical
  unfold Lam
  have hz : ∃ z, ¬ I.Lazy P z := by
    by_contra hc
    push Not at hc
    obtain ⟨u⟩ := ‹Nonempty A›
    obtain ⟨z, hz, _⟩ := hP.top u (I.inU_facts P u (Or.inr (hc u))).2.2.1
    exact I.K_ne_single z hz.1.1 _ ((hc z).2.symm.trans hz.2)
  obtain ⟨z, hz⟩ := hz
  exact card_lt_univ_of_notMem (x := z) (by simpa using hz)

/-- the smallest value of Σ -/
noncomputable def sig0 : ℤ := ∑ i, -I.low0 i

/-- Σ lies in an interval with `15n + 1` integers -/
theorem Sig_range (P : State A G) (hP : I.TT P) : I.sig0 ≤ I.Sig P ∧ I.Sig P ≤ I.sig0 + 15 * Fintype.card A := by
  have h := fun i => I.phi_range i (P i) (hP.adm i)
  refine ⟨sum_le_sum fun i _ => (h i).1, ?_⟩
  have := sum_le_sum fun i (_ : i ∈ (univ : Finset A)) => (h i).2
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at this
  unfold Sig sig0; linarith

/-- Σ counted from 0 -/
noncomputable def sigN (P : State A G) : ℕ := (I.Sig P - I.sig0).toNat

theorem sigN_bound (P : State A G) (hP : I.TT P) : I.sigN P < 15 * Fintype.card A + 1 := by
  have := I.Sig_range P hP; unfold sigN; omega

/-- the place of `(Σ, |C|, −Λ)` -/
noncomputable def keyS (P : State A G) (C : A → Option A) : ℕ :=
  I.sigN P * (Fintype.card A * (Fintype.card A + 1) / 2) + plat (Fintype.card A) (nC C) (I.Lam P)

theorem keyS_lt [Nonempty A] (P : State A G) (C : A → Option A) (hP : I.TT P) (hC : I.CSys P C) :
    I.keyS P C < (15 * Fintype.card A + 1) * (Fintype.card A * (Fintype.card A + 1) / 2) :=
  pair_bound (I.sigN_bound P hP) (plat_lt _ _ _ (I.nC_le P C hC) (I.Lam_lt P hP))

theorem keyS_mono [Nonempty A] (P P' : State A G) (C C' : A → Option A) (hP : I.TT P) (hC : I.CSys P C) (hP' : I.TT P')
    (h : I.Sig P < I.Sig P' ∨ (I.Sig P = I.Sig P' ∧ (nC C < nC C' ∨ (nC C = nC C' ∧ I.Lam P' < I.Lam P)))) :
    I.keyS P C < I.keyS P' C' := by
  have h1 := I.Sig_range P hP
  have h2 := I.Sig_range P' hP'
  refine pair_lt (plat_lt _ _ _ (I.nC_le P C hC) (I.Lam_lt P hP)) ?_
  rcases h with h | ⟨h, h'⟩
  · left; unfold sigN; omega
  · right; exact ⟨by unfold sigN; rw [h], plat_mono _ _ _ _ _ h' (I.nC_le P C hC) (I.Lam_lt P hP)⟩

/-- the place of the key `(Φ, Σ, |C|, −Λ)` -/
noncomputable def key (P : State A G) (C : A → Option A) : ℕ :=
  I.Phi P * ((15 * Fintype.card A + 1) * (Fintype.card A * (Fintype.card A + 1) / 2)) + I.keyS P C

/-- `(P, C)` is a regular pair -/
def Reg (s : State A G × (A → Option A)) : Prop := I.TT s.1 ∧ I.CSys s.1 s.2

/-- the key of `(P', C')` is larger than the key of `(P, C)`, for `(Φ, Σ, |C|, −Λ)` in lexicographic order -/
def KeyLt (P : State A G) (C : A → Option A) (P' : State A G) (C' : A → Option A) : Prop :=
  I.Phi P < I.Phi P' ∨ (I.Phi P = I.Phi P' ∧ (I.Sig P < I.Sig P' ∨ (I.Sig P = I.Sig P' ∧
    (nC C < nC C' ∨ (nC C = nC C' ∧ I.Lam P' < I.Lam P)))))

/-- an improvement of `s`, as in the text: a regular pair with a larger key -/
def Improves (s s' : State A G × (A → Option A)) : Prop := I.Reg s' ∧ I.KeyLt s.1 s.2 s'.1 s'.2

/-- a climbing improvement of `s`: a regular pair for which Σ is larger and Φ not smaller, or Φ and Σ are the same and `(|C|, −Λ)` is larger -/
def Climbs (s s' : State A G × (A → Option A)) : Prop := I.Reg s' ∧ I.Better s.1 s.2 s'.1 s'.2

/-- a climbing improvement is an improvement, neither Φ nor Σ falls, and Φ changes only if Σ rises -/
theorem Climbs.facts {I : Core A G} {s s' : State A G × (A → Option A)} (h : I.Climbs s s') :
    I.Improves s s' ∧ I.Phi s.1 ≤ I.Phi s'.1 ∧ I.Sig s.1 ≤ I.Sig s'.1 ∧ (I.Sig s.1 = I.Sig s'.1 → I.Phi s.1 = I.Phi s'.1) := by
  obtain ⟨h1, h2⟩ := h
  unfold Better Better2 at h2
  exact ⟨⟨h1, by unfold KeyLt; omega⟩, by omega, by omega, by omega⟩

/-- `s 0, …, s k` is a run of `k` steps of the kind `R` from a regular pair -/
def IsRun (R : State A G × (A → Option A) → State A G × (A → Option A) → Prop) (k : ℕ) (s : ℕ → State A G × (A → Option A)) : Prop :=
  I.Reg (s 0) ∧ ∀ i, i < k → R (s i) (s (i + 1))

end Core
end EFX.K4
