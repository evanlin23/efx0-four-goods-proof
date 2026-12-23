import Lean4k.Rounds.Key
import Lean4k.Rounds.Reduce
import Lean4k.Main
/-! # A state without a valid split has an improvement, and runs are short -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- the number of values of the key `(Φ, Σ, |C|, −Λ)` for `n` agents -/
def keys (n : ℕ) : ℕ := (n + 1) * ((15 * n + 1) * (n * (n + 1) / 2))

/-- the bound for climbing improvements -/
def cubic (n : ℕ) : ℕ := (15 * n + 1) * n * (n + 1) / 2

theorem cubic_eq (n : ℕ) : cubic n = (15 * n + 1) * (n * (n + 1) / 2) := by
  unfold cubic
  rw [mul_assoc, Nat.mul_div_assoc _ (Nat.even_mul_succ_self n).two_dvd]

theorem cubic_mono {n m : ℕ} (h : n ≤ m) : cubic n ≤ cubic m := by unfold cubic; gcongr

theorem keys_mono {n m : ℕ} (h : n ≤ m) : keys n ≤ keys m := by unfold keys; gcongr

variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- **every regular pair whose state has no valid split has a climbing improvement** -/
theorem climb_exists [Nonempty A] (s : State A G × (A → Option A)) (hs : I.Reg s) (hns : ¬ I.HasSplit s.1) : ∃ s', I.Climbs s s' := by
  by_contra hno
  push Not at hno
  have h : I.Ctx s.1 s.2 := ⟨⟨hs.1, hs.2, fun P' C' h1 h2 hb => hno (P', C') ⟨⟨h1, h2⟩, hb⟩⟩, hns⟩
  obtain ⟨F⟩ := I.frame_exists _ _ h
  exact I.path_contradiction _ _ h F (I.lemma6_2 _ _ h F)

theorem improvement_exists [Nonempty A] (s : State A G × (A → Option A)) (hs : I.Reg s) (hns : ¬ I.HasSplit s.1) : ∃ s', I.Improves s s' :=
  (I.climb_exists s hs hns).imp fun _ h => h.facts.1

theorem key_lt [Nonempty A] (s : State A G × (A → Option A)) (hs : I.Reg s) : I.key s.1 s.2 < keys (Fintype.card A) :=
  pair_bound (I.Phi_bound s.1) (I.keyS_lt _ _ hs.1 hs.2)

theorem key_mono [Nonempty A] (s s' : State A G × (A → Option A)) (hs : I.Reg s) (h : I.Improves s s') : I.key s.1 s.2 < I.key s'.1 s'.2 := by
  obtain ⟨⟨h1, _⟩, hb⟩ := h
  exact pair_lt (I.keyS_lt _ _ hs.1 hs.2) (hb.imp id fun h => ⟨h.1, I.keyS_mono _ _ _ _ hs.1 hs.2 h1 h.2⟩)

theorem keyS_climb [Nonempty A] (s s' : State A G × (A → Option A)) (hs : I.Reg s) (h : I.Climbs s s') : I.keyS s.1 s.2 < I.keyS s'.1 s'.2 := by
  obtain ⟨⟨h1, _⟩, hb⟩ := h
  exact I.keyS_mono _ _ _ _ hs.1 hs.2 h1 (hb.imp (fun h => h.2) fun h => h.2)

variable {I} in
theorem IsRun.reg {R : State A G × (A → Option A) → State A G × (A → Option A) → Prop} (hR : ∀ s s', R s s' → I.Reg s')
    {k : ℕ} {s : ℕ → State A G × (A → Option A)} (h : I.IsRun R k s) (i : ℕ) (hi : i ≤ k) : I.Reg (s i) := by
  cases i with
  | zero => exact h.1
  | succ i => exact hR _ _ (h.2 i hi)

/-- a run is shorter than a bound for a number that rises in every step -/
theorem run_bound (R : State A G × (A → Option A) → State A G × (A → Option A) → Prop) (hR : ∀ s s', R s s' → I.Reg s')
    (f : State A G × (A → Option A) → ℕ) (N : ℕ) (hN : ∀ s, I.Reg s → f s < N) (hf : ∀ s s', I.Reg s → R s s' → f s < f s')
    (k : ℕ) (s : ℕ → State A G × (A → Option A)) (h : I.IsRun R k s) : k < N := by
  have key : ∀ i, i ≤ k → i ≤ f (s i) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih => intro hi; exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (hf _ _ (h.reg hR i (by omega)) (h.2 i hi)))
  exact (key k le_rfl).trans_lt (hN _ (h.reg hR k le_rfl))

/-- **every run of improvements has fewer than `keys n` steps**, whatever improvements are chosen -/
theorem run_lt [Nonempty A] (k : ℕ) (s : ℕ → State A G × (A → Option A)) (h : I.IsRun I.Improves k s) : k < keys (Fintype.card A) :=
  I.run_bound I.Improves (fun _ _ h => h.1) (fun s => I.key s.1 s.2) _ I.key_lt I.key_mono k s h

/-- **every run of climbing improvements has fewer than `cubic n` steps** -/
theorem climb_lt [Nonempty A] (k : ℕ) (s : ℕ → State A G × (A → Option A)) (h : I.IsRun I.Climbs k s) : k < cubic (Fintype.card A) :=
  I.run_bound I.Climbs (fun _ _ h => h.1) (fun s => I.keyS s.1 s.2) _
    (fun s hs => by rw [cubic_eq]; exact I.keyS_lt _ _ hs.1 hs.2) I.keyS_climb k s h

/-- if every regular pair without a valid split has a step, and runs are bounded, then a run to a valid split exists from every regular pair -/
theorem run_exists (R : State A G × (A → Option A) → State A G × (A → Option A) → Prop) (hR : ∀ s s', R s s' → I.Reg s')
    (hex : ∀ s, I.Reg s → ¬ I.HasSplit s.1 → ∃ s', R s s') (N : ℕ) (hN : ∀ k s, I.IsRun R k s → k < N)
    (s₀ : State A G × (A → Option A)) (h₀ : I.Reg s₀) : ∃ k s, s 0 = s₀ ∧ I.IsRun R k s ∧ k < N ∧ I.HasSplit (s k).1 := by
  classical
  by_contra hno
  push Not at hno
  have long : ∀ k, ∃ s, s 0 = s₀ ∧ I.IsRun R k s := by
    intro k
    induction k with
    | zero => exact ⟨fun _ => s₀, rfl, h₀, fun i hi => absurd hi (by omega)⟩
    | succ k ih =>
      obtain ⟨s, h1, h2⟩ := ih
      obtain ⟨s', hs'⟩ := hex _ (h2.reg hR k le_rfl) (hno k s h1 h2 (hN k s h2))
      refine ⟨fun i => if i ≤ k then s i else s', by simpa using h1, by simpa using h2.1, fun i hi => ?_⟩
      by_cases hik : i = k
      · subst hik; simpa using hs'
      · simp only [show i ≤ k by omega, show i + 1 ≤ k by omega, if_true]; exact h2.2 i (by omega)
  obtain ⟨s, _, h⟩ := long N
  exact lt_irrefl _ (hN _ s h)

theorem reg_exists : ∃ P, I.Reg (P, fun _ => none) := by
  obtain ⟨P, hP⟩ := I.tt_nonempty; exact ⟨P, hP, I.csys_none P⟩

end Core

/-- strong EFX₀ of the model from `EFX0G` -/
theorem efx0_of (I : EFX.Inst) (X : I.Alloc) (hX : EFX0G I.v X) : I.EFX0 X := by
  intro i j hij g hg
  have := hX i j hij g hg
  simp only [EFX.Inst.bundleVal, finSum_eq, ← Finset.sum_filter]
  convert this using 2
  · ext x; simp [and_comm, eq_comm]
  · ext x; simp

end EFX.K4
