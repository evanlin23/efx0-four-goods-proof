import Lean4k.Exchanges.Exchange
/-! # Exchanges: small exchanges (Lemmas 4.1 and 4.2) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

theorem Falls.frozen {I : Core A G} {P P' : State A G} {y : A} (h : I.Falls P P' y) : I.Frozen P y := by
  exact h.1.frozen

theorem Falls.moves {I : Core A G} {P P' : State A G} {y : A} (h : I.Falls P P' y) : P' y ≠ P y := fun e => by
  obtain ⟨hz, hn⟩ := h
  rw [e, hz.2.1] at hn
  rcases hn with e' | e'
  · exact I.ne_ab y (singleton_injective e')
  · exact I.K_ne_single y hz.1.1 _ e'.symm

theorem Falls.phi {I : Core A G} {P P' : State A G} {y : A} (h : I.Falls P P' y) : I.phi y (P' y) < I.phi y (P y) := by
  have hm := I.phi_mild y h.1.1
  rw [h.1.2.1]; rcases h.2 with e | e <;> rw [e] <;> omega

/-- **small exchange**: some free agents change their bases to admissible bases with at most two goods, the bases are again pairwise
disjoint, and no `φ_i` drops. Then no `φ_i` rises. -/
theorem small_exchange {P P' : State A G} (hP : I.Maximal P)
    (hm : ∀ i, P' i ≠ P i → I.Free P i ∧ I.Adm i (P' i) ∧ (P' i).card ≤ 2) (hd : ∀ i j, i ≠ j → Disjoint (P' i) (P' j))
    (h : ∀ i, I.phi i (P i) ≤ I.phi i (P' i)) (i : A) : I.phi i (P' i) = I.phi i (P i) := by
  have ha : ∀ i, I.Adm i (P' i) := fun i => by
    by_cases e : P' i = P i
    exacts [e ▸ hP.adm i, (hm i e).2.1]
  have nf : ∀ y, ¬ I.Falls P P' y := fun y hy => (hm y hy.moves).1 hy.frozen
  by_contra hne
  exact hP.no_exchange I ⟨⟨fun i => I.adm_sub i (ha i), hd⟩, fun y g h1 h2 h3 => absurd ⟨g, h1, h2⟩ (hm y h3).1, fun y _ => Or.inr ⟨ha y, h y⟩,
    fun y h1 h2 => by have := (hm y h1).2.2; omega, fun y hy => absurd hy (nf y)⟩ i (Or.inl ⟨lt_of_le_of_ne (h i) (Ne.symm hne), fun y hy => absurd hy (nf y)⟩)

/-- a state in which one free agent takes other goods of its base and of `J` -/
theorem update_disj (P : State A G) (hP : I.IsState P) (x : A) (T : Finset G) (hT : T ⊆ P x ∪ J P) (i j : A) (hij : i ≠ j) :
    Disjoint (Function.update P x T i) (Function.update P x T j) := by
  have hTd : ∀ j, j ≠ x → Disjoint T (P j) := fun j hj => disjoint_left.2 fun g hg hgj => by
    rcases mem_union.1 (hT hg) with h | h
    · exact disjoint_left.1 (hP.disj j x hj) hgj h
    · exact (mem_J P g).1 h j hgj
  by_cases hi : i = x
  · subst hi; rw [Function.update_self, Function.update_of_ne hij.symm]; exact hTd j hij.symm
  · by_cases hj : j = x
    · subst hj; rw [Function.update_self, Function.update_of_ne hi]; exact (hTd i hi).symm
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact hP.disj i j hij

/-- **no better pair, (a)** -/
theorem own_a (P : State A G) (hP : I.Maximal P) (m : A) (hm : I.Free P m) (T : Finset G) (ha : I.Adm m T) (hT : T ⊆ P m ∪ J P)
    (hc : T.card ≤ 2) : I.phi m T ≤ I.phi m (P m) := by
  by_contra hcon
  push Not at hcon
  have mv : ∀ i, Function.update P m T i ≠ P i → i = m := fun i hi => by by_contra h; exact hi (Function.update_of_ne h _ _)
  have := I.small_exchange hP (P' := Function.update P m T) (fun i hi => by rw [mv i hi, Function.update_self]; exact ⟨hm, ha, hc⟩)
    (I.update_disj P hP.valid.toIsState m T hT) (fun i => by
      by_cases hi : i = m
      · subst hi; rw [Function.update_self]; exact hcon.le
      · rw [Function.update_of_ne hi]) m
  rw [Function.update_self] at this; omega

/-- **no better pair, (b)**: the lead good of a pair agent is not loose, and if the agent is locked, no good of `E_q` is loose -/
theorem own_b (P : State A G) (hP : I.Maximal P) (q : A) (hq : I.Pair P q) :
    I.tq P q ∉ J P ∧ (I.Locked q → Disjoint (I.E P q) (J P)) := by
  have ht := hq.tab hP.toRegular
  have hf := I.tab_facts q _ ht
  have key : ∀ e ∈ I.R q \ P q, e ∈ J P → ¬ (e = I.topE q (P q) ∨ I.Locked q) := by
    intro e he heJ h
    obtain ⟨k, hk, ha, hphi⟩ := I.better_pair q _ ht e he h
    have := I.own_a P hP q hq.free {e, k} ha (by
      intro g hg
      rw [mem_insert, mem_singleton] at hg
      rcases hg with rfl | rfl
      exacts [mem_union_right _ heJ, mem_union_left _ hk]) card_le_two
    omega
  exact ⟨fun h => key _ hf.2.2.2.2.1 h (Or.inl rfl), fun hL => disjoint_left.2 fun e he heJ => key e he heJ (Or.inr hL)⟩

end Core
end EFX.K4
