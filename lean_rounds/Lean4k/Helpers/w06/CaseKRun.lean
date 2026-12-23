import Lean4k.Helpers.w06.Walk
import Lean4k.S6.Start
/-! # The cycle of 7.3 -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)
variable {P : State A G} {C : A → Option A} {F : I.Frame P C} {L : Ld A G}

/-- what an agent gets in an exchange -/
theorem One.gets3 (hP : I.Max2 P) {y n : A} {B D : Finset G} (h : I.One P F.nx y n B D) :
    I.Hard P n B ∨ (I.Soft P n ∧ B = I.K n) ∨ (I.ZU P n ∧ (B = {I.b n} ∨ B = I.K n)) ∨ (I.InH P n ∧ B = {I.a n}) := by
  rcases h with ⟨hy, rfl, rfl, _⟩ | ⟨α, hh, ho, rfl, rfl, _⟩ | ⟨α, _, hl, rfl, rfl, _⟩ | ⟨α, _, _, hz, _, rfl, rfl, _⟩ | ⟨α, _, _, _, hz, _, rfl, _⟩ | ⟨α, _, _, hz, _, _, rfl, rfl, _⟩
  · left
    rcases hy with ⟨g, hg, hn⟩ | hy
    · rw [hg]; exact ⟨(F.frz y g hg hn).1, fun h => I.K_ne_single _ h.1.1.1 g h.2.symm⟩
    · rcases F.hh y hy with h' | ⟨h', e, _⟩
      · exact h'.2
      · have hQ := I.inH_InQ P _ h'
        exact ⟨(I.tab_edge _ _ _ hQ).2 e, fun h'' => I.inU_not_Q P _ (Or.inl h''.1) hQ⟩
  · exact Or.inl (I.exits P hP y hh α ho).1
  · exact Or.inr (Or.inl ⟨hl.1, hl.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hz, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hz, Or.inr rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hz.1, rfl⟩))

/-- the cycle: the walk from `f` to `v` is carried out, and `v` gives `K_f` to `f`. Then Φ and Σ do not change. -/
theorem caseK_run (hP : I.Max2 P) (hC : I.CSys P C) (h : L.Ok I F) (ha : L.Acyc I F) (v f : A) (hv : I.Lazy P v) (hs : L.σ v = none)
    (hf : I.ZU P f) (hfv : L.Reach I F f v) (α : Arc A G) (hα : I.IsOption P v α) (hp : α.path = []) (hK : I.K f ⊂ α.T)
    (hD : α.D ⊆ I.GJ P C) (hd : ∀ m, Disjoint α.D (L.cost m)) :
    ∃ P' : State A G, I.TT P' ∧ I.Phi P = I.Phi P' ∧ I.Sig P = I.Sig P' ∧ I.CSys P' C ∧ I.Quiet P P' C ∧ P' f = I.K f ∧
      (∀ y m, y ≠ v → L.Reach I F f y → L.Reach I F y v → L.Nx I F y m → P' m = L.gv I P y) ∧
      ∀ m, P' m = P m ∨ m = f ∨ ∃ y, y ≠ v ∧ L.Reach I F f y ∧ L.Reach I F y v ∧ L.Nx I F y m ∧ P' m = L.gv I P y := by
  classical
  have hvU : I.InU P v := Or.inr hv
  have hvf : f ≠ v := fun e => (I.zt_facts' P f hf.1).1 (e ▸ hvU)
  have hnv : ∀ z, ¬ L.Nx I F v z := fun z hz => by
    rcases hz with ⟨β, h1, _⟩ | ⟨_, h1, _⟩
    · rw [hs] at h1; cases h1
    · exact I.dom_not_U P v (h1.imp id Or.inr) hvU
  let W : Finset A := univ.filter fun y => L.Reach I F f y ∧ L.Reach I F y v
  have hW : ∀ y, y ∈ W ↔ L.Reach I F f y ∧ L.Reach I F y v := fun y => by simp [W]
  have hvW : v ∈ W := (hW v).2 ⟨hfv, .refl⟩
  have hfW : f ∈ W := (hW f).2 ⟨.refl, hfv⟩
  let tg : A → A := fun y => if y = v then f else if h : ∃ z, L.Nx I F y z then h.choose else y
  let gv : A → Finset G := fun y => if y = v then I.K f else L.gv I P y
  let D : A → Finset G := fun y => if y = v then I.K f ∩ J P else L.cost y
  have tv : tg v = f := by simp [tg]
  have gvv : gv v = I.K f := by simp [gv]
  have Dv : D v = I.K f ∩ J P := by simp [D]
  have gvn : ∀ y, y ≠ v → gv y = L.gv I P y := fun y hy => by simp [gv, hy]
  have Dn : ∀ y, y ≠ v → D y = L.cost y := fun y hy => by simp [D, hy]
  have htg : ∀ y ∈ W, y ≠ v → L.Nx I F y (tg y) := fun y hy hne => by
    have hex : ∃ z, L.Nx I F y z := by
      rcases Relation.ReflTransGen.cases_head ((hW y).1 hy).2 with e | ⟨z, hz, _⟩
      exacts [absurd e hne, ⟨z, hz⟩]
    simp only [tg, if_neg hne, dif_pos hex]; exact hex.choose_spec
  have tW : ∀ y ∈ W, tg y ∈ W := fun y hy => by
    by_cases e : y = v
    · rw [e, tv]; exact hfW
    · have h1 := htg y hy e
      obtain ⟨h2, h3⟩ := (hW y).1 hy
      refine (hW _).2 ⟨h2.tail h1, ?_⟩
      rcases Relation.ReflTransGen.cases_head h3 with e' | ⟨z, hz, hr⟩
      · exact absurd e' e
      · rw [Ld.nx_fun I h1 hz]; exact hr
  have nof : ∀ y ∈ W, y ≠ v → tg y ≠ f := fun y hy hne e =>
    ha f (Relation.TransGen.tail' ((hW y).1 hy).1 (e ▸ htg y hy hne))
  have back : ∀ y ∈ W, ∃ y' ∈ W, tg y' = y := fun y hy => by
    obtain ⟨h1, h2⟩ := (hW y).1 hy
    rcases Relation.ReflTransGen.cases_tail h1 with e | ⟨x, hx, hxy⟩
    · exact ⟨v, hvW, tv.trans e.symm⟩
    · have hxW : x ∈ W := (hW x).2 ⟨hx, .head hxy h2⟩
      have : x ≠ v := by rintro rfl; exact hnv _ hxy
      exact ⟨x, hxW, Ld.nx_fun I (htg x hxW this) hxy⟩
  have hKD : I.K f ∩ J P ⊆ α.D := by rw [hα.2.1]; exact inter_subset_inter_right hK.1
  have hKc := I.K_card f hf.1.1.1
  have hr : I.Run F ∅ (fun _ => ∅) W tg gv D := by
    refine ⟨by simp, by simp, by simp, by simp, fun y _ y' _ hne => ?_, fun y hy => ?_, fun y hy y' hy' e => ?_, by simp,
      fun y hy => Or.inr (back y hy), fun y hy _ => tW y hy, fun y hy _ => tW y hy, ?_⟩
    · by_cases e : y = v <;> by_cases e' : y' = v
      · exact absurd (e.trans e'.symm) hne
      · rw [e, Dv, Dn y' e']; exact disjoint_of_subset_left hKD (hd y')
      · rw [e', Dv, Dn y e]; exact (disjoint_of_subset_left hKD (hd y)).symm
      · rw [Dn y e, Dn y' e']; exact h.dj y y' hne
    · by_cases e : y = v
      · subst e; rw [tv, gvv, Dv]; exact .sub α hvU hα hp hf hK rfl rfl
      · rw [gvn y e, Dn y e]; exact Ld.one I hP h (htg y hy e)
    · by_cases e1 : y = v <;> by_cases e2 : y' = v
      · exact e1.trans e2.symm
      · rw [e1, tv] at e; exact absurd e.symm (nof y' hy' e2)
      · rw [e2, tv] at e; exact absurd e (nof y hy e1)
      · exact Ld.nx_inj I ha ((hW y).1 hy).1 ((hW y').1 hy').1 (htg y hy e1) (e ▸ htg y' hy' e2)
    · intro z hz hb y hy h3
      rcases hb with ⟨hb, _⟩ | ⟨y', hy', e, hb⟩
      · simp at hb
      have e1 : y ≠ v := by rintro rfl; rw [gvv, hKc] at h3; omega
      have e2 : y' ≠ v := by
        rintro rfl; rw [gvv] at hb; exact I.K_ne_single f hf.1.1.1 _ hb
      rw [gvn y e1] at h3 ⊢; rw [gvn y' e2] at hb
      exact Ld.noK I hP h (e ▸ htg y' hy' e2) hz hb (htg y hy e1) h3
  -- there is no option in full on the cycle, so no committed agent
  have noO : ∀ y ∈ W, ∀ β, L.σ y = some β → I.IsOption P y β → y ∈ L.Ch := fun y hy β h1 h2 => by
    by_contra h3
    have e : y ≠ v := by rintro rfl; rw [hs] at h1; cases h1
    refine I.run_strict P hP C F _ _ W tg gv D hr y hy (Or.inl ⟨h.host y β h1, β, h2, ?_, ?_⟩)
    · exact Ld.nx_fun I (htg y hy e) (Or.inl ⟨β, h1, rfl⟩)
    · rw [gvn y e, Ld.gv_full I h1 h3]
  have cW : ∀ y ∈ W, C y = none := fun y hy => by
    by_contra hc
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hc
    obtain ⟨h1, h2⟩ := h.com y x hx
    exact h2 (noO y hy _ h1 (I.commit_option P hP y x (hC.com y x hx)))
  have DG : ∀ y ∈ W, D y ⊆ I.GJ P C := fun y hy => by
    by_cases e : y = v
    · rw [e, Dv]; exact hKD.trans hD
    · rw [Dn y e]
      cases h1 : L.σ y with
      | none => rw [Ld.cost_none h1]; exact empty_subset _
      | some β =>
        by_cases hc : y ∈ L.Ch
        · rw [Ld.cost_ch h1 hc]; exact empty_subset _
        · rw [Ld.cost_full h1 hc]; exact h.gj y β h1 (cW y hy)
  obtain ⟨P', a1, a2, a3, a4, a5, a6, a7⟩ := I.run_even P hP C F ∅ _ W tg gv D hr hC rfl tW cW DG (fun y hy hz hb => by
    have e : y ≠ v := by
      rintro rfl; rw [gvv] at hb; exact I.K_ne_single f hf.1.1.1 _ hb
    rw [gvn y e] at hb
    obtain ⟨hc, β, h1, h2, h3⟩ := Ld.gv_b I hP h (htg y hy e) hz hb
    have hh := h.host y β h1
    obtain ⟨_, g, hg, hg'⟩ := I.option_zu P hP y hh β h3 (h2 ▸ hz)
    refine ⟨g, h2 ▸ hg, ?_⟩
    rcases mem_union.1 (I.option_sub P hP y hh β h3 hg') with h4 | h4
    · rcases hh with hh | hh
      · exact Or.inr (Or.inr ⟨y, hh, h4⟩)
      · exact Or.inr (Or.inl ⟨y, hh, cW y hy, h4⟩)
    · exact Or.inl (h.gj y β h1 (cW y hy) h4))
  refine ⟨P', a1, a2, a3, a4, a5, by rw [← gvv, ← a6 v hvW, tv], fun y m e h1 h2 h3 => ?_, fun m => ?_⟩
  · have hy := (hW y).2 ⟨h1, h2⟩
    rw [Ld.nx_fun I h3 (htg y hy e), a6 y hy, gvn y e]
  by_cases hm : m ∈ W
  · obtain ⟨y, hy, rfl⟩ := back m hm
    by_cases e : y = v
    · rw [e]; exact Or.inr (Or.inl tv)
    · exact Or.inr (Or.inr ⟨y, e, ((hW y).1 hy).1, ((hW y).1 hy).2, htg y hy e, by rw [a6 y hy, gvn y e]⟩)
  · exact Or.inl (a7 m hm)

theorem Ld.cost_J (hP : I.Max2 P) (h : L.Ok I F) (y : A) : L.cost y ⊆ J P := by
  cases h1 : L.σ y with
  | none => rw [Ld.cost_none h1]; exact empty_subset _
  | some β =>
    by_cases hc : y ∈ L.Ch
    · rw [Ld.cost_ch h1 hc]; exact empty_subset _
    · rw [Ld.cost_full h1 hc]
      rcases h.arc y β h1 with h2 | h2
      · rw [h2.2.1]; exact inter_subset_right
      · exact (I.landing_cost P hP y (h.host y β h1) β h2).1

/-- a state with the same Φ and Σ is maximal too -/
theorem max2_of_eq (hP : I.Max2 P) (P' : State A G) (h : I.TT P') (h1 : I.Phi P = I.Phi P') (h2 : I.Sig P = I.Sig P') : I.Max2 P' :=
  ⟨h, fun Q hQ hb => hP.max Q hQ (by unfold Better2 at hb ⊢; rw [h1, h2]; exact hb)⟩

end Core
end EFX.K4
