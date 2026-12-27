import Lean4k.Loading.Small
/-! # The main agents: (L7), soft agents (Lemma 7.1), and the second good of a leader (Lemma 7.2) -/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- two chains that end in the same element and that no arrow enters start in the same element, if every element has at most one predecessor -/
theorem chain_eq {A : Type} (r : A → A → Prop) (inj : ∀ x x' y, r x y → r x' y → x = x') (p q m : A) (hp : ∀ x, ¬ r x p) (hq : ∀ x, ¬ r x q)
    (h : Relation.ReflTransGen r p m) (h' : Relation.ReflTransGen r q m) : p = q := by
  induction h with
  | refl =>
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨c, _, hc⟩
    exacts [e, absurd hc (hp c)]
  | @tail b c _ hbc ih =>
    rcases Relation.ReflTransGen.cases_tail h' with e | ⟨d, h1, h2⟩
    · exact absurd (e ▸ hbc) (hq b)
    · exact ih (inj _ _ _ h2 hbc ▸ h1)

/-- the first step of a walk to another agent -/
theorem WReach.first {A : Type} {f : A → A} {act : A → Prop} {x y : A} (h : WReach f act x y) (hne : x ≠ y) : act x ∧ WReach f act (f x) y := by
  obtain ⟨n, h1, e⟩ := h
  cases n with
  | zero => exact absurd e hne
  | succ n => exact ⟨h1 0 (by omega), n, fun i hi => h1 (i + 1) (by omega), e⟩

/-- two agents that reach each other are equal if walks stop -/
theorem WReach.antisymm {A : Type} {f : A → A} {act : A → Prop} {x y : A} (hs : WStops f act x) (h : WReach f act x y) (h' : WReach f act y x) :
    x = y := by
  by_contra hne
  obtain ⟨h1, h2⟩ := h.first hne
  exact hs.irr h1 (h2.trans h')

variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core

/-- the loadings of Section 7: all small agents are loaded, no walk returns, and (L7) holds: if we go back from a released soft agent along landings, we
come to a loaded agent that is not soft -/
structure MLoad (I : Core A G) (P : State A G) (C : A → Option (A × G)) (s : A → A) (l : Ld A G) : Prop where
  L : I.Load P C l
  ac : I.Acyc P s l
  sm : ∀ m, I.Small P m → m ∈ l.L
  l7 : ∀ m ∈ l.R, I.Soft P m → ∃ m₀ ∈ l.L, ¬ I.Soft P m₀ ∧ Relation.ReflTransGen (I.Lands P l) m₀ m

variable {I : Core A G} {P : State A G} {C : A → Option (A × G)} {s : A → A} {l : Ld A G} {H : A → Finset G}

/-- **soft agents**: if nobody lands on the soft agent `j`, then the landings from `j` end at an agent that is not released. So no run contains all
gifts along the walk from `j` (`Load.land_run`). -/
theorem MLoad.soft_end (M : I.MLoad P C s l) (hP : I.Regular P) (j : A) (hj : I.Soft P j) (hno : ∀ y, ¬ I.Lands P l y j) :
    ∃ m, m ∈ l.L ∧ m ∉ l.R ∧ I.Reach P s l j m ∧ ∀ x, ¬ I.Lands P l m x := by
  obtain ⟨m, h1, h2, h3, h4⟩ := M.L.land_end j (M.sm j hj.small) hj
  refine ⟨m, h1, fun hR => ?_, lands_reach h3, h4⟩
  obtain ⟨m₀, _, h6, h7⟩ := M.l7 m hR h2
  have e : j = m₀ := chain_eq (I.Lands P l) (fun _ _ _ h h' => M.L.land_inj hP h h') j m₀ m hno (fun x hx => h6 hx.2.2.1) h3 h7
  exact h6 (e ▸ hj)

/-- a loaded agent that gives `{b_w}` to a leader `w` is released -/
theorem Load.gives_b (L : I.Load P C l) (hP : I.Regular P) (hs : I.Succ P s) {y : A} (hy : I.Act P l y) (hw : I.Leader P (nx s l y))
    (e : I.gift P l y = {I.b (nx s l y)}) : y ∈ l.R := by
  rcases hy with h | h
  · by_contra hr
    have := L.two hP y h
    rw [gift_load h hr] at e; rw [e] at this; simp at this
  · rw [L.nx_frozen h] at hw
    obtain ⟨g, hg, hn⟩ := h
    exact absurd (hs y g hg hn).1 (hw.no_need g)

/-- **the second good of a leader** -/
theorem MLoad.second (M : I.MLoad P C s l) (hO : I.Optimal P) (hC : I.CSys P C) (hg : nC C = I.gam P) (hs : I.Succ P s) (w : A) (hw : I.Leader P w)
    (hnr : ∀ z, I.Reach P s l w z → z ∉ l.R) (hb : I.b w ∈ J P) (k : G) (hk : k ∈ I.K w) (hk' : k ∈ J P ∨ ∃ o, k ∈ P o ∧ (P o).card ≤ 2) :
    ∃ m ∈ l.L, m ∉ l.R ∧ (I.Full P C m ∨ I.Reach P s l w m) ∧ (I.b w ∈ l.T m ∨ k ∈ l.T m) := by
  classical
  by_contra hcon
  push Not at hcon
  have hP := hO.maximal
  have hreg := hP.toRegular
  have L := M.L
  have hwA : I.Act P l w := Or.inr hw.frozen
  obtain ⟨v, hv, hv'⟩ := (M.ac w).end
  have hKc := I.K_card w hw.1.1
  have gb : ∀ z, I.Reach P s l w z → I.Act P l z → I.b w ∉ I.gift P l z ∧ ¬ I.K w ⊂ I.gift P l z := fun z hz ha => by
    rcases ha with h | h
    · rw [gift_load h (hnr z hz)]
      have := hcon z h (hnr z hz) (Or.inr hz)
      exact ⟨this.1, fun hss => this.2 (hss.1 hk)⟩
    · rw [L.gift_frozen h]
      exact ⟨(mem_J P _).1 hb z, fun hss => by have := card_lt_card hss; rw [h.card] at this; omega⟩
  obtain ⟨n, P', e, hact, R⟩ := L.open hP hs hv hv' {I.b w} (singleton_subset_iff.2 hb)
    (fun z T => I.small_ok P _ (by simp) (fun g hg => hP.valid.v1 g (by rw [mem_singleton] at hg; rwa [hg])) z T)
    (fun z hz ha => disjoint_singleton_left.2 (gb z hz ha).1) (Or.inr ⟨hw, Or.inl rfl⟩)
    (fun _ _ => ⟨fun z hz ha => (gb z hz ha).2, k, hk, hk'⟩) (fun z hz hz' => absurd hz (hnr z hz'))
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact hv' (e ▸ hwA)
  obtain ⟨hR', hSig, hM⟩ := R.main hP hs
  set u := nx s l w with hu
  have hwu : I.Reach P s l w u := (WReach.refl w).step hwA
  have hgw : I.gift P l w = {I.a w} := by rw [L.gift_frozen hw.frozen, hw.2.1]
  have hEu : I.IsEdge u (P u) {I.a w} := by
    obtain ⟨g, hg', hn'⟩ := id hw.frozen
    rw [hu, L.nx_frozen hw.frozen]
    have := (hs w g hg' hn').1
    rwa [singleton_injective (hg'.symm.trans hw.2.1)] at this
  have hU : I.Soft P u ∨ I.Lazy P u := by
    have h1 := (hM 1 (by omega)).1
    have e1 : wH I P s l w {I.b w} 1 = {I.a w} := by rw [show 1 = 0 + 1 from rfl, wH_succ]; exact hgw
    rcases h1 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd hEu (Leader.no_need (I := I) h _)
    · exact h
    · exact Or.inl h
  by_cases huL : u ∈ l.L
  · have huR := hnr u hwu
    have h1 := (L.gift_run hP hs R (e ▸ hv') hwu huL huR).1
    obtain ⟨m, a1, _, a3, a4⟩ := L.land_end _ (M.sm _ h1.small) h1
    have h2 : I.Reach P s l w m := by
      have := hwu.step (Or.inl huL)
      rw [nx_load huL] at this; exact this.trans (lands_reach a3)
    exact L.land_run hP hs R (e ▸ hv') h2 a1 (hnr m h2) a4
  · have hlz : I.Lazy P u := hU.resolve_left fun h => huL (M.sm u h.small)
    have huA : ¬ I.Act P l u := fun h => h.elim huL hlz.free
    obtain rfl : n = 1 := by
      by_contra h; exact huA (hact 1 (by omega))
    have hu' : u ∉ l.L := huL
    have H0 : wH I P s l w {I.b w} 0 = {I.b w} := rfl
    have H1 : wH I P s l w {I.b w} 1 = {I.a w} := by rw [show 1 = 0 + 1 from rfl, wH_succ]; exact hgw
    have hC' : I.CSys P' C := by
      refine I.commits_survive hP hs R C hC fun m x e hc => ?_
      have hf := L.full m (.com m (by rw [hc]; simp))
      have hT := (hf.2.2.1 x e hc).2
      have h1 := hcon m hf.1 hf.2.1 (Or.inl (.com m (by rw [hc]; simp)))
      rw [← hT]
      refine ⟨fun i hi e' => ?_, fun i hi => ?_, fun i hi hl he hss => ?_⟩
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · have e' : w = m := e'
          exact L.free m hf.1 (e' ▸ hw.frozen)
        · have e' : u = m := e'
          exact huL (e' ▸ hf.1)
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · rw [H0]; exact disjoint_singleton_left.2 h1.1
        · rw [H1]; exact disjoint_singleton_left.2 fun h => I.not_needed P hreg.valid m (L.free m hf.1) _ (L.sub m hf.1 h) ⟨u, hEu⟩
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact h1.2 (hss.1 hk)
        · exact absurd (show I.Leader P u from hl).frozen hlz.free
    have hgam := I.nC_le_gam P' C hC'
    rw [hg] at hgam
    have hLam : I.Lam P' < I.Lam P := by
      unfold Lam
      have pw : P' w = {I.b w} := (hM 0 (by omega)).2
      have pu : P' u = {I.a w} := (hM 1 (by omega)).2.trans H1
      refine card_lt_card ⟨fun z hz => ?_, fun h => ?_⟩
      · simp only [mem_filter, mem_univ, true_and] at hz ⊢
        by_cases h1 : z = w
        · subst h1; exact absurd (hz.2.symm.trans pw) (I.K_ne_single z hz.1.1 _)
        · by_cases h2 : z = u
          · rw [h2] at hz; exact absurd (hz.2.symm.trans pu) (I.K_ne_single u hz.1.1 _)
          · have : P' z = P z := R.out z fun i hi e' => by
              rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
              exacts [h1 e'.symm, h2 e'.symm]
            exact ⟨hz.1, this ▸ hz.2⟩
      · have := h (mem_filter.2 ⟨mem_univ u, hlz⟩)
        simp only [mem_filter, mem_univ, true_and] at this
        exact I.K_ne_single u this.1.1 _ (this.2.symm.trans pu)
    refine hO.max P' hR' (Or.inr ⟨hSig.symm, ?_⟩)
    omega

end Core
end EFX.K4
