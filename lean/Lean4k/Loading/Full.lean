import Lean4k.Loading.Add
/-! # Loading: the full agents (first part of Lemma 6.6) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable {I : Core A G} {P : State A G} {C : A → Option (A × G)} {s : A → A} {l : Ld A G}

/-- if only full agents are loaded and nobody is released, then no walk returns: nobody falls on a closed walk, because all gifts are edges -/
theorem Load.acyc_full (L : I.Load P C l) (hP : I.Maximal P) (hC : I.CSys P C) (hs : I.Succ P s) (hR : l.R = ∅)
    (hL : ∀ m ∈ l.L, I.Full P C m) : I.Acyc P s l := by
  intro x₀
  refine (walk_dich (nx s l) (I.Act P l) x₀).resolve_right fun hall => ?_
  obtain ⟨m, r, hr, e, inj⟩ := walk_cycle (nx s l) x₀
  set x := (nx s l)^[m] x₀ with hx
  have ha : ∀ i, I.Act P l ((nx s l)^[i] x) := fun i => by rw [hx, ← Function.iterate_add_apply]; exact hall _
  have hrel : ∀ z, z ∉ l.R := fun z h => by rw [hR] at h; simp at h
  have hE : ∀ z, I.Act P l z → I.IsEdge (nx s l z) (P (nx s l z)) (I.gift P l z) := fun z hz => by
    rcases hz with h | h
    · rw [nx_load h, gift_load h (hrel z)]; exact L.edge z h
    · rw [L.nx_frozen h, L.gift_frozen h]
      obtain ⟨g, hg, hn⟩ := h
      rw [hg]; exact (hs _ g hg hn).1
  have hne : ∀ z, I.Act P l z → nx s l z ≠ z := fun z hz h => by
    have := hE z hz
    rw [h] at this
    rcases hz with hz | hz
    · exact L.ne z hz ((nx_load hz).symm.trans h)
    · rw [L.gift_frozen hz] at this
      obtain ⟨g, hg⟩ := I.edge_nonempty _ _ _ this
      exact disjoint_left.1 (I.edge_disj _ this) hg hg
  set v := (nx s l)^[r - 1] x with hv
  have hvx : nx s l v = x := by
    rw [hv, ← Function.iterate_succ_apply' (nx s l), Nat.succ_eq_add_one, Nat.sub_add_cancel hr]; exact e
  have hav : I.Act P l v := ha _
  have h2 : 2 ≤ r := by
    by_contra h
    obtain rfl : r = 1 := by omega
    exact hne x (ha 0) hvx
  have hEx : I.IsEdge x (P x) (I.gift P l v) := by have := hE v hav; rwa [hvx] at this
  obtain ⟨P', R⟩ := L.run hP hs x r hr inj (fun i _ => ha i) True (I.gift P l v) v rfl
    (fun _ => ⟨h2, fun hf => ⟨by rw [← L.nx_frozen (s := s) hf, hvx], L.gift_frozen hf⟩, fun _ g hg => mem_union.2 ((L.gift_sub v hav g hg).imp id (·.1)),
      fun h3 z T hz => by
        rcases hav with h | h
        · rw [gift_load h (hrel v)]; exact L.min v h z T hz
        · rw [L.gift_frozen h, h.card] at h3; omega,
      fun hm hp => absurd (hL v (hav.resolve_right hp.free)) hm.2⟩) (fun h => absurd trivial h)
    (fun i hi => L.gift_disj hP.toRegular v _ hav (ha i) fun h => by have := inj _ _ (by omega) (by omega) (hv.symm.trans h); omega)
    (Or.inl hEx) (fun hl h => absurd hEx (hl.not_edge _ (Or.inl h))) (fun i _ h => absurd h (hrel _))
  have hM := (R.main hP hs).2.2
  have nf : ∀ i, i < r → ¬ I.Frozen P ((nx s l)^[i] x) := fun i hi hf => by
    have h1 := R.frozen_falls hP hs i hi hf
    have h3 := (hM i hi).2
    have h4 := h1.2
    rw [h3] at h4
    refine h1.1.not_edge _ h4 ?_
    rcases i with _ | i
    · exact hEx
    · rw [wH_succ]; simp only [Function.iterate_succ_apply']; exact hE _ (ha i)
  have hxL := (ha 0).resolve_right (nf 0 hr)
  have hvL := hav.resolve_right (nf (r - 1) (by omega))
  have h3 := (R.two_goods hP hs 0 hr hEx (by
    show 2 ≤ (I.gift P l v).card
    rw [gift_load hvL (hrel v)]; exact L.two hP.toRegular v hvL)).1
  exact h3.small.not_full hC (hL _ hxL)

/-- the full agents are loaded as in (L3) -/
theorem full_load (hP : I.Maximal P) (hC : I.CSys P C) (hs : I.Succ P s) :
    ∃ (l : Ld A G) (H : A → Finset G), I.Load P C l ∧ I.Hold P C l H ∧ I.Acyc P s l ∧ l.R = ∅ ∧ ∀ m, m ∈ l.L ↔ I.Full P C m := by
  classical
  have hR := hP.toRegular
  have h1 : ∀ m, ∃ p : A × Finset G, I.Full P C m → I.IsEdge p.1 (P p.1) p.2 ∧ p.1 ≠ m ∧
      ((∃ x e, C m = some (x, e) ∧ p = (x, insert e (P m))) ∨ (C m = none ∧ ¬ I.Modest P C p.1 ∧ p.2 = P m)) := fun m => by
    by_cases hf : I.Full P C m
    swap
    · exact ⟨(m, ∅), fun h => absurd h hf⟩
    cases hc : C m with
    | some p =>
      have h := hC.com m p.1 p.2 hc
      exact ⟨(p.1, insert p.2 (P m)), fun _ => ⟨h.2.2.2.1, h.2.2.1, Or.inl ⟨p.1, p.2, rfl, rfl⟩⟩⟩
    | none =>
      cases hf with
      | com _ h => exact absurd hc h
      | base _ x h hE hl hp =>
        refine ⟨(x, P m), fun _ => ⟨hE, fun e => ?_, Or.inr ⟨rfl, fun h' => h'.elim hl fun h' => h'.2 (hp h'.1), rfl⟩⟩⟩
        simp only at e; subst e
        obtain ⟨g, hg⟩ := I.edge_nonempty _ _ _ hE
        exact disjoint_left.1 (I.edge_disj _ hE) hg hg
  choose p hp using h1
  let l : Ld A G := ⟨univ.filter fun m => I.Full P C m, ∅, fun m => (p m).1, fun m => (p m).2, fun _ => 0⟩
  let H : A → Finset G := fun m => if I.Full P C m then (p m).2 ∩ J P else ∅
  have mL : ∀ m, m ∈ l.L ↔ I.Full P C m := by simp [l]
  have H1 : ∀ m, I.Full P C m → H m = (p m).2 ∩ J P := fun m h => if_pos h
  have H0 : ∀ m, ¬ I.Full P C m → H m = ∅ := fun m h => if_neg h
  have PJ : ∀ m, P m ∩ J P = ∅ := fun m => by
    ext g; simp only [mem_inter, notMem_empty, iff_false, not_and]; exact fun h h' => (mem_J P g).1 h' m h
  -- the cost is the good of the commit, or nothing
  have cst : ∀ m, I.Full P C m → (∃ x e, C m = some (x, e) ∧ e ∈ J P ∧ (p m).1 = x ∧ (p m).2 = insert e (P m) ∧ (p m).2 ∩ J P = {e}) ∨
      (C m = none ∧ ¬ I.Modest P C (p m).1 ∧ (p m).2 = P m ∧ (p m).2 ∩ J P = ∅) := fun m hf => by
    rcases (hp m hf).2.2 with ⟨x, e, h, h'⟩ | ⟨h, h', h''⟩
    · have he := (hC.com m x e h).2.1
      exact Or.inl ⟨x, e, h, he, by rw [h'], by rw [h'], by rw [h']; simp only; rw [insert_inter_of_mem he, PJ m]; rfl⟩
    · exact Or.inr ⟨h, h', h'', by rw [h'', PJ m]⟩
  have sub : ∀ m, I.Full P C m → P m ⊆ (p m).2 ∧ (p m).2 ⊆ P m ∪ J P := fun m hf => by
    rcases cst m hf with ⟨x, e, _, he, _, h, _⟩ | ⟨_, _, h, _⟩ <;> rw [h]
    · exact ⟨subset_insert _ _, insert_subset (mem_union_right _ he) subset_union_left⟩
    · exact ⟨subset_rfl, subset_union_left⟩
  have mn : ∀ m, I.Full P C m → ∀ y T, y ≠ m → I.IsEdge y (P y) T → ¬ T ⊂ (p m).2 := fun m hf y T hy hE => by
    rcases cst m hf with ⟨x, e, hc, _, _, h, _⟩ | ⟨_, _, h, _⟩ <;> rw [h]
    · exact (hC.com m x e hc).2.2.2.2.1 y T hy hE
    · exact hR.valid.v3 m y T (Ne.symm hy) hE
  have dj : ∀ m m', I.Full P C m → I.Full P C m' → m ≠ m' → Disjoint ((p m).2 ∩ J P) ((p m').2 ∩ J P) := fun m m' h h' hne => by
    rcases cst m h with ⟨x, e, hc, _, _, _, h1⟩ | ⟨_, _, _, h1⟩ <;> rcases cst m' h' with ⟨x', e', hc', _, _, _, h1'⟩ | ⟨_, _, _, h1'⟩ <;> rw [h1, h1']
    · exact disjoint_singleton.2 (hC.inj m m' x x' e e' hne hc hc')
    all_goals simp
  have L : I.Load P C l := by
    refine ⟨fun m hm => Or.inr (((mL m).1 hm).kind hC), empty_subset _, fun m hm => (hp m ((mL m).1 hm)).2.1, fun m hm => (hp m ((mL m).1 hm)).1,
      fun m hm => (sub m ((mL m).1 hm)).2, fun m hm => ?_, fun m hm => mn m ((mL m).1 hm),
      fun m hm m' hm' _ _ hne => dj m m' ((mL m).1 hm) ((mL m').1 hm') hne, fun m hf => ⟨(mL m).2 hf, by simp [l], fun x e hc => ?_, fun hc => ?_⟩,
      fun m hm h => absurd ((mL m).1 hm) (h.not_full hC), fun m hm => by simp [l] at hm, fun m hm h => absurd ((mL m).1 hm) h.2⟩
    · have hf := (mL m).1 hm
      obtain ⟨g, hg⟩ := card_pos.1 (show 0 < (P m).card by
        rcases hf.kind hC with h | h
        · rw [h.card]; omega
        · have := h.1; omega)
      exact ⟨g, (sub m hf).1 hg, hg⟩
    · rcases cst m hf with ⟨x', e', hc', _, h, h', _⟩ | ⟨h, _⟩
      · rw [hc] at hc'; cases hc'; exact ⟨h, h'⟩
      · rw [hc] at h; cases h
    · rcases cst m hf with ⟨x', e', hc', _⟩ | ⟨_, h, h', _⟩
      · rw [hc] at hc'; cases hc'
      · exact ⟨h, h'⟩
  refine ⟨l, H, L, ⟨fun m => ?_, fun m m' hne => ?_, fun m y T hy hE => ?_, fun m hm => H0 m fun h => hm ((mL m).2 h), fun m hm _ g hg => ⟨m, ?_⟩,
    fun m hf => H1 m hf, fun m hm h => absurd ((mL m).1 hm) (h.not_full hC)⟩, L.acyc_full hP hC hs rfl fun m => (mL m).1, rfl, mL⟩
  · by_cases h : I.Full P C m
    · rw [H1 m h]; exact inter_subset_right
    · rw [H0 m h]; exact empty_subset _
  · by_cases h : I.Full P C m
    · by_cases h' : I.Full P C m'
      · rw [H1 m h, H1 m' h']; exact dj m m' h h' hne
      · rw [H0 m' h']; exact disjoint_empty_right _
    · rw [H0 m h]; exact disjoint_empty_left _
  · by_cases h : I.Full P C m
    · rw [H1 m h]
      intro hss
      exact mn m h y T hy hE (lt_of_lt_of_le hss (union_subset (sub m h).1 inter_subset_left))
    · rw [H0 m h, union_empty]; exact hR.valid.v3 m y T (Ne.symm hy) hE
  · rw [H1 m ((mL m).1 hm)]; exact hg

end Core
end EFX.K4
