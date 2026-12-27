import Lean4k.Loading.Walks
/-! # Loading: landing (Lemma 6.5) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core

/-- the loaded agent `m` **lands on** the soft agent `j` -/
def Lands (I : Core A G) (P : State A G) (l : Ld A G) (m j : A) : Prop := m ∈ l.L ∧ m ∉ l.R ∧ I.Soft P j ∧ l.ex m = j

variable {I : Core A G} {P : State A G} {C : A → Option (A × G)} {s : A → A} {l : Ld A G}

/-- if the exit of a loaded agent is soft or lazy, then it is soft, the edge is `K`, and the agent is not released, so it lands -/
theorem Load.lands (L : I.Load P C l) (hP : I.Regular P) (m : A) (h : m ∈ l.L) (hx : I.Soft P (l.ex m) ∨ I.Lazy P (l.ex m)) :
    I.Lands P l m (l.ex m) ∧ l.T m = I.K (l.ex m) := by
  have h1 := I.soft_of_two P _ hx _ (L.edge m h) (L.two hP m h)
  refine ⟨⟨h, fun hr => ?_, h1.1, rfl⟩, h1.2⟩
  rcases (L.rels m hr).1 with h2 | h2
  · exact h1.1.2.1 h2.frozen
  · have := h2.1.1; have := h1.1.small.2; omega

theorem Lands.T {m j : A} (h : I.Lands P l m j) (L : I.Load P C l) (hP : I.Regular P) : l.T m = I.K j := by
  obtain ⟨h1, _, h3, rfl⟩ := h
  exact (L.lands hP m h1 (Or.inl h3)).2

/-- **landing, (a)**: at most one loaded agent lands on `j` … -/
theorem Load.land_inj (L : I.Load P C l) (hP : I.Regular P) {m m' j : A} (h : I.Lands P l m j) (h' : I.Lands P l m' j) : m = m' := by
  obtain ⟨g, hg, hg'⟩ := L.meet m h.1
  have h1 := L.sub m' h'.1
  rw [h'.T L hP, ← h.T L hP] at h1
  rcases mem_union.1 (h1 hg) with h2 | h2
  exacts [I.unique_holder P hP.valid.toIsState hg' h2, absurd hg' ((mem_J P g).1 h2 m)]

/-- … and none does if `K_j ⊆ B_v ∪ J` for an agent `v` that is not loaded, for example if `K_j ⊆ J`. Step 4 of Proposition 7.3 uses this form. -/
theorem Load.land_none (L : I.Load P C l) (hP : I.Regular P) {v j : A} (hv : v ∉ l.L) (hK : I.K j ⊆ P v ∪ J P) (m : A) :
    ¬ I.Lands P l m j := fun h => by
  obtain ⟨g, hg, hg'⟩ := L.meet m h.1
  rw [h.T L hP] at hg
  rcases mem_union.1 (hK hg) with h2 | h2
  exacts [hv (I.unique_holder P hP.valid.toIsState h2 hg' ▸ h.1), (mem_J P g).1 h2 m hg']

theorem lands_reach {j m : A} (h : Relation.ReflTransGen (I.Lands P l) j m) : I.Reach P s l j m := by
  induction h with
  | refl => exact WReach.refl _
  | tail _ h2 ih =>
    have := ih.step (Or.inl h2.1)
    rwa [nx_load h2.1, h2.2.2.2] at this

/-- **landing, (b)**, first part: the landings from a loaded soft agent end at a loaded soft agent -/
theorem Load.land_end (L : I.Load P C l) (j : A) (hj : j ∈ l.L) (hs : I.Soft P j) :
    ∃ m, m ∈ l.L ∧ I.Soft P m ∧ Relation.ReflTransGen (I.Lands P l) j m ∧ ∀ x, ¬ I.Lands P l m x := by
  induction hk : l.rk j using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    by_cases h : ∃ x, I.Lands P l j x
    · obtain ⟨x, hx⟩ := h
      have h1 := (L.small j hj hs.small hx.2.1).2
      obtain ⟨_, _, h2, rfl⟩ := id hx
      obtain ⟨h3, h4⟩ := h1 h2
      obtain ⟨m, a1, a2, a3, a4⟩ := ih _ (hk ▸ h4) _ h3 h2 rfl
      exact ⟨m, a1, a2, .head hx a3, a4⟩
    · push Not at h; exact ⟨j, hj, hs, .refl, h⟩

/-- **landing, (b)**, second part: no run contains the gift of the last agent if it is not released -/
theorem Load.land_run (L : I.Load P C l) (hP : I.Maximal P) (hs : I.Succ P s) {cl : Prop} {x m : A} {n : ℕ} {B : Finset G} {P' : State A G}
    (R : I.Run P s cl (n + 1) (fun i => (nx s l)^[i] x) (wH I P s l x B) P') (hv : ¬ I.Act P l ((nx s l)^[n] x))
    (hz : I.Reach P s l x m) (hL : m ∈ l.L) (hR : m ∉ l.R) (hno : ∀ x, ¬ I.Lands P l m x) : False :=
  hno _ ⟨hL, hR, (L.gift_run hP hs R hv hz hL hR).1, rfl⟩

end Core
end EFX.K4
