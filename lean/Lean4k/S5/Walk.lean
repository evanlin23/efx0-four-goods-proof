import Lean4k.S5.L5_5
import Lean4k.S4.L4_9
/-! # One step of the map s: what an agent gives, and where the goods come from -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the agents on which `hop` is defined -/
def Dom (P : State A G) (x : A) : Prop := I.Frozen P x ∨ I.InS P x ∨ I.InH P x

theorem inH_InQ (P : State A G) (y : A) (h : I.InH P y) : I.InQ P y := by cases h <;> assumption

theorem dom_not_Q0 (P : State A G) (hP : I.Max2 P) (y : A) (h : I.Dom P y) : ¬ I.InQ0 P y := fun h' => by
  rcases h with h | h | h
  · exact (I.lemma4_4a P hP y h'.1).1 h
  · exact I.inS_not_Q P y h h'.1
  · exact h'.2 h

theorem dom_not_U (P : State A G) (y : A) (h : I.Dom P y) : ¬ I.InU P y := fun h' => by
  rcases h with h | h | h
  · exact (I.inU_facts P y h').2.1 h
  · rcases h' with h' | h'
    · exact h.2.2.2 h'
    · have := h.2.2.1; rw [h'.2, I.K_card y h'.1.1] at this; omega
  · exact I.inU_not_Q P y h' (I.inH_InQ P y h)

namespace Frame
variable {I} {P : State A G} {C : A → Option A} (F : I.Frame P C)

open Classical in
/-- what `y` hands to `s(y)` -/
noncomputable def gv (y : A) : Finset G := if I.InS P y then
    (match F.σ y with
      | some α => (match C α.x with
        | some x => I.T3 x
        | none => α.T)
      | none => ∅)
  else P y

/-- the goods of the landing on a committed agent -/
noncomputable def lnd (y : A) : Finset G := match F.σ y with
  | some α => (match C α.x with
    | some x => P α.x ∪ I.cst P α.x x
    | none => ∅)
  | none => ∅

open Classical in
/-- the goods that are used in the step at `y` -/
noncomputable def Src (y : A) : Finset G := if I.InS P y then I.zone P y ∪ F.DS y ∪ F.lnd y else P y

/-- an agent of S uses an option, or lands on a committed agent -/
theorem S_cases (hP : I.Max2 P) (hC : I.CSys P C) (y : A) (hy : I.InS P y) :
    ∃ α, F.σ y = some α ∧ α.D ⊆ I.GJ P C ∧ F.DS y = α.D ∧
      ((I.IsOption P y α ∧ C α.x = none ∧ F.hop y = α.x ∧ F.gv y = α.T ∧ F.lnd y = ∅) ∨
       (I.IsLanding P y α ∧ ∃ x, C α.x = some x ∧ I.IsCommit P α.x x ∧ F.hop y = x ∧ F.gv y = I.T3 x ∧
          F.lnd y = P α.x ∪ I.cst P α.x x)) := by
  obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 (F.all y hy)
  have h := (F.cov.ok y α hα).2
  refine ⟨α, hα, h.2, by simp [DS, hα], ?_⟩
  rcases h.1 with h1 | ⟨h1, h2⟩
  · have : C α.x = none := by
      rcases hc : C α.x with _ | x
      · rfl
      · exact absurd (Or.inr (hC.com _ _ hc).1) (I.exits P hP y (Or.inl hy) α h1).2.1
    exact Or.inl ⟨h1, this, by simp [hop, hy, exitS, hα, this], by simp [gv, hy, hα, this], by simp [lnd, hα, this]⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h2
    exact Or.inr ⟨h1, x, hx, hC.com _ _ hx, by simp [hop, hy, exitS, hα, hx], by simp [gv, hy, hα, hx], by simp [lnd, hα, hx]⟩

theorem not_S (y : A) (h : ¬ I.InS P y) : F.hop y = F.nx y ∧ F.gv y = P y ∧ F.Src y = P y := by
  simp [hop, gv, Src, h]

theorem lazy_cend_card (hP : I.Max2 P) (u : A) (h : I.Lazy P u) : (P (I.cend P u)).card = 2 := by
  rcases I.cend_eq_or P hP u with e | e
  · rw [e, h.2]; exact I.K_card u h.1.1
  · exact I.inQ_card P _ e.1

theorem commit_card (hP : I.Max2 P) (u x : A) (h : I.IsCommit P u x) : (I.T3 x).card = 3 := by
  have h1 := card_lt_card h.2.2
  rw [lazy_cend_card hP u h.1] at h1
  have : (I.T3 x).card ≤ 3 := card_le_three
  omega

/-- the edge of a commit: `P_z ⊆ T_x`, the rest is in J, `x` is frozen -/
theorem commit_facts (hP : I.Max2 P) (u x : A) (h : I.IsCommit P u x) :
    I.Frozen P x ∧ I.Hard P x (I.T3 x) ∧ I.cst P u x ⊆ J P ∧ I.T3 x = P (I.cend P u) ∪ I.cst P u x ∧ (I.cst P u x).Nonempty := by
  have h3 := commit_card hP u x h
  obtain ⟨hU, hc, hss⟩ := h
  have hf := (I.cend_card P hP u (Or.inr hU)).1
  have hJ : I.cst P u x ⊆ J P := fun g hg => by
    have := mem_sdiff.1 hg; exact (mem_union.1 (hc.2.2.1 this.1)).resolve_left this.2
  have hne : (I.cst P u x).Nonempty := sdiff_nonempty.2 fun h => hss.2 h
  refine ⟨?_, hc.2.1, hJ, (union_sdiff_of_subset hss.1).symm, hne⟩
  rcases I.hard_owner P hP.toTT x _ hc.2.1 (I.claim_owner P hP.toTT _ x _ hf hc).2 with h | h | h
  · exact h
  · obtain ⟨g, hg⟩ := hne
    exact absurd h (I.lemma4_7 P hP _ x hf _ hc.2.2.1 hc.2.1 ⟨g, mem_inter.2 ⟨(mem_sdiff.1 hg).1, hJ hg⟩⟩)
  · have h2 := (I.tab_edge _ _ _ h).1 hc.2.1.1
    have := I.E_card P x h
    unfold E at this; rw [← h2, h3] at this; omega

/-- the exit of a commit holds its top -/
theorem commit_top (hP : I.Max2 P) (u x : A) (h : I.IsCommit P u x) : P x = {I.a x} := by
  have h3 := commit_card hP u x h
  exact (I.edge_three x (P x) (I.T3 x) (hP.adm x) h.2.1.2.1.1 h3.ge).2.1

/-- one step of a walk outside the nodes: `s(y)` gets a complete hard edge -/
theorem hop_edge (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (hC : I.CSys P C) (y : A) (hy : I.Dom P y)
    (hz : ¬ I.ZU P y) : I.Hard P (F.hop y) (F.gv y) ∧ I.Dom P (F.hop y) ∧ (I.InS P y → I.Frozen P (F.hop y) ∨ I.InH P (F.hop y)) := by
  by_cases hS : I.InS P y
  · obtain ⟨α, hα, _, _, ⟨h1, h2, h3, h4, _⟩ | ⟨h1, x, h2, h2', h3, h4, _⟩⟩ := F.S_cases hP hC y hS
    · have he := I.exits P hP y (Or.inl hS) α h1
      have := he.2.2.1 (I.cost_nonempty P hP y hS α (Or.inl h1))
      rw [h3, h4]; exact ⟨he.1, this.elim Or.inl fun h => Or.inr (Or.inr h), fun _ => this⟩
    · have hf := commit_facts hP _ x h2'
      rw [h3, h4]; exact ⟨hf.2.1, Or.inl hf.1, fun _ => Or.inl hf.1⟩
  obtain ⟨e1, e2, _⟩ := F.not_S y hS
  rw [e1, e2]
  refine ⟨?_, ?_, fun h => absurd h hS⟩ <;> rcases hy with ⟨g, hg, hn⟩ | hy | hy
  · rw [hg]; exact ⟨(F.frz y g hg hn).1, fun h => I.K_ne_single _ h.1.1.1 g h.2.symm⟩
  · exact absurd hy hS
  · rcases F.hh y hy with h | ⟨h, e, _⟩
    · exact h.2
    · have hQ := I.inH_InQ P _ h
      exact ⟨(I.tab_edge _ _ _ hQ).2 e, fun h' => I.inU_not_Q P _ (Or.inl h'.1) hQ⟩
  · have hE := (F.frz y g hg hn).1
    have hh : I.Hard P (F.nx y) {g} := ⟨hE, fun h => I.K_ne_single _ h.1.1.1 g h.2.symm⟩
    rcases I.live_cases P hP.toTT h0 _ (I.hard_live P _ _ hh) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact absurd hE ((I.lemma4_4a P hP _ h).2.1 g)
    · exfalso
      have hf := I.inU_facts P _ h
      have ha : g = I.a (F.nx y) := singleton_injective ((hf.2.2.2.2 _).1 hh)
      obtain ⟨z, hz', haz⟩ := hP.top _ hf.2.2.1
      have : z = y := I.unique_holder P hP.valid.toIsState (g := g) (by rw [hz'.2, haz, ha]; simp) (by rw [hg]; simp)
      subst this
      exact hz ⟨hz', _, h, haz.symm⟩
  · exact absurd hy hS
  · rcases F.hh y hy with h | ⟨h, _⟩
    · rcases I.hard_owner P hP.toTT _ _ h.2 (I.inQ_card P y (I.inH_InQ P y hy)).ge with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact absurd h' h.1
    · exact Or.inr (Or.inr h)

/-- the agents whose bases are used in the step at `y` -/
def Anc (y x : A) : Prop := I.Desc P y x ∨ (I.InS P y ∧ ∃ α x', F.σ y = some α ∧ C α.x = some x' ∧ I.IsLanding P y α ∧ x = α.x)

theorem mem_Src (hP : I.Max2 P) (hC : I.CSys P C) (y : A) (g : G) (hg : g ∈ F.Src y) :
    (∃ x, g ∈ P x ∧ F.Anc y x) ∨ (g ∈ J P ∧ I.InS P y ∧ ∃ α, F.σ y = some α ∧ α.D ⊆ I.GJ P C ∧
      (g ∈ α.D ∨ ∃ x', I.IsLanding P y α ∧ C α.x = some x' ∧ g ∈ I.cst P α.x x')) := by
  by_cases hS : I.InS P y
  · obtain ⟨α, hα, hD, hD', h⟩ := F.S_cases hP hC y hS
    simp only [Src, hS, if_true, mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨x, hx, hgx⟩ := (I.mem_zone P y g).1 hg; exact Or.inl ⟨x, hgx, Or.inl hx⟩
    · rw [hD'] at hg; exact Or.inr ⟨(mem_sdiff.1 (hD hg)).1, hS, α, hα, hD, Or.inl hg⟩
    · rcases h with ⟨_, _, _, _, e⟩ | ⟨h1, x, h2, h2', _, _, e⟩
      · rw [e] at hg; simp at hg
      · rw [e, mem_union] at hg
        rcases hg with hg | hg
        · exact Or.inl ⟨_, hg, Or.inr ⟨hS, α, x, hα, h2, h1, rfl⟩⟩
        · exact Or.inr ⟨(commit_facts hP _ x h2').2.2.1 hg, hS, α, hα, hD, Or.inr ⟨x, h1, h2, hg⟩⟩
  · rw [(F.not_S y hS).2.2] at hg; exact Or.inl ⟨y, hg, Or.inl Relation.ReflTransGen.refl⟩

theorem desc_cases {y x : A} (h : I.Desc P y x) : x = y ∨ I.InQ0 P x := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨c, _, hc⟩
  exacts [Or.inl e, Or.inr hc.2.1]

theorem anc_unique (hP : I.Max2 P) (y y' x : A) (hy : I.Dom P y) (hy' : I.Dom P y') (h : F.Anc y x) (h' : F.Anc y' x) : y = y' := by
  have key : ∀ y y', I.Dom P y → I.Desc P y x → ¬ ∃ α x', F.σ y' = some α ∧ C α.x = some x' ∧ I.IsLanding P y' α ∧ x = α.x := by
    rintro y y' hy h ⟨α, x', _, _, hl, rfl⟩
    rcases desc_cases h with e | e
    · exact I.dom_not_U P y hy (e ▸ Or.inl hl.1)
    · exact I.inU_not_Q P _ (Or.inl hl.1) e.1
  rcases h with h | ⟨_, h⟩ <;> rcases h' with h' | ⟨_, h'⟩
  · exact I.root_unique P hP.toTT y y' x h h' (I.dom_not_Q0 P hP y hy) (I.dom_not_Q0 P hP y' hy')
  · exact absurd h' (key y y' hy h)
  · exact absurd h (key y' y hy' h')
  · obtain ⟨α, _, h1, _, h2, e⟩ := h
    obtain ⟨α', _, h1', _, h2', e'⟩ := h'
    exact I.landing_inj P hP C F y y' α α' h1 h1' h2 h2' (e.symm.trans e')

/-- different agents use different goods -/
theorem src_disj (hP : I.Max2 P) (hC : I.CSys P C) (y y' : A) (hy : I.Dom P y) (hy' : I.Dom P y') (hne : y ≠ y') :
    Disjoint (F.Src y) (F.Src y') := disjoint_left.2 fun g hg hg' => by
  have cG : ∀ u x, C u = some x → g ∈ I.cst P u x → g ∉ I.GJ P C := fun u x h h' h'' =>
    (mem_sdiff.1 h'').2 (by simp only [comGoods, mem_filter, mem_univ, true_and]; exact ⟨u, x, h, h'⟩)
  rcases F.mem_Src hP hC y g hg with ⟨x, hx, ha⟩ | ⟨hJ, hS, α, hα, hD, h⟩ <;>
    rcases F.mem_Src hP hC y' g hg' with ⟨x', hx', ha'⟩ | ⟨hJ', hS', α', hα', hD', h'⟩
  · obtain rfl := I.unique_holder P hP.valid.toIsState hx hx'
    exact hne (F.anc_unique hP y y' x hy hy' ha ha')
  · exact (mem_J P g).1 hJ' x hx
  · exact (mem_J P g).1 hJ x' hx'
  · rcases h with h | ⟨x, hl, hc, h⟩ <;> rcases h' with h' | ⟨x', hl', hc', h'⟩
    · exact disjoint_left.1 (F.cov.disj y y' α α' hne hα hα') h h'
    · exact cG _ _ hc' h' (hD h)
    · exact cG _ _ hc h (hD' h')
    · by_cases e : α.x = α'.x
      · exact hne (I.landing_inj P hP C F y y' α α' hα hα' hl hl' e)
      · exact disjoint_left.1 (hC.disj _ _ _ _ e hc hc') h h'

/-- the step at `y`: `f` are the new bases of the other agents (path agents and a soft agent on which `y` lands), and `gv y` is handed on -/
structure Step (y : A) (f : A → Option (Finset G)) : Prop where
  dom : ∀ m B, f m = some B → F.Anc y m ∧ m ≠ y ∧
    ((I.InQ0 P m ∧ (B = I.E P m ∨ ∃ k ∈ P m, B = {I.tq P m, k})) ∨ (I.Soft P m ∧ B = I.K m))
  land : ∀ α x, I.InS P y → F.σ y = some α → C α.x = some x → f α.x = some (I.K α.x)
  sub : ∀ m B, f m = some B → B ⊆ F.Src y
  gsub : F.gv y ⊆ F.Src y
  fresh : ∀ x g, g ∈ P x → x ≠ y → f x = none → g ∉ F.gv y ∧ ∀ m B, f m = some B → g ∉ B
  disj : ∀ m m' B B', m ≠ m' → f m = some B → f m' = some B' → Disjoint B B'
  gdisj : ∀ m B, f m = some B → Disjoint B (F.gv y)

theorem exists_step (hP : I.Max2 P) (hC : I.CSys P C) (y : A) : ∃ f, F.Step y f := by
  classical
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  by_cases hS : I.InS P y
  swap
  · obtain ⟨_, e2, e3⟩ := F.not_S y hS
    refine ⟨fun _ => none, by simp, fun _ _ h => absurd h hS, by simp, by rw [e2, e3], fun x g hg hx _ => ⟨?_, by simp⟩, by simp, by simp⟩
    rw [e2]; exact fun h => hx (uh hg h)
  have hSrc : F.Src y = I.zone P y ∪ F.DS y ∪ F.lnd y := by simp [Src, hS]
  have dq : ∀ m B, I.Desc P y m ∧ m ≠ y ∧ (B = I.E P m ∨ ∃ k ∈ P m, B = {I.tq P m, k}) → F.Anc y m ∧ m ≠ y ∧
      ((I.InQ0 P m ∧ (B = I.E P m ∨ ∃ k ∈ P m, B = {I.tq P m, k})) ∨ (I.Soft P m ∧ B = I.K m)) := fun m B h =>
    ⟨Or.inl h.1, h.2.1, Or.inl ⟨(desc_cases h.1).resolve_left h.2.1, h.2.2⟩⟩
  obtain ⟨α, hα, hD, hDS, ⟨h1, h2, _, h4, h5⟩ | ⟨h1, x, h2, h2', _, h4, h5⟩⟩ := F.S_cases hP hC y hS
  · obtain ⟨f, hf, _⟩ := I.deliver_option P hP y (Or.inl hS) α h1
    rw [h5, union_empty, hDS] at hSrc
    refine ⟨f, fun m B h => dq m B (hf.dom m B h), fun α' x _ h h' => ?_, by rw [hSrc]; exact hf.sub, by rw [hSrc, h4]; exact hf.wsub, by rw [h4]; exact hf.fresh,
      hf.disj, by rw [h4]; exact hf.wdisj⟩
    rw [hα] at h; cases h; rw [h2] at h'; cases h'
  · obtain ⟨f, hf⟩ := I.deliver_landing P hP y (Or.inl hS) α h1
    have hc := commit_facts hP _ x h2'
    have hs := h1.1
    have hjy : α.x ≠ y := fun e => hS.2.2.2 (e ▸ hs)
    have hcend : I.cend P α.x = α.x := I.cend_one P hP _ (by rw [hs.2.2]; simp)
    have hT3 : I.T3 x = P α.x ∪ I.cst P α.x x := by rw [← hcend]; conv_lhs => rw [hc.2.2.2.1]
                                                    rw [hcend]
    have hfj : f α.x = none := by
      by_contra h
      obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 h
      have := hf.dom _ _ hB
      exact I.inU_not_Q P _ (Or.inl hs) ((desc_cases this.1).resolve_left hjy).1
    have hGJ : ∀ g, g ∈ α.D → g ∉ I.cst P α.x x := fun g h h' =>
      (mem_sdiff.1 (hD h)).2 (by simp only [comGoods, mem_filter, mem_univ, true_and]; exact ⟨_, x, h2, h'⟩)
    have hWT : ∀ B, B ⊆ I.zone P y ∪ α.D → (∀ g ∈ P α.x, g ∉ B) → Disjoint B (I.T3 x) := fun B hB hB' => disjoint_left.2 fun g hg hg' => by
      rw [hT3, mem_union] at hg'
      rcases hg' with h | h
      · exact hB' g h hg
      · rcases mem_union.1 (hB hg) with h' | h'
        · exact disjoint_left.1 (I.zone_disj_J P y) h' (hc.2.2.1 h)
        · exact hGJ g h' h
    have hKT : Disjoint (I.K α.x) (I.T3 x) := hWT _ (h1.2.2.1 ▸ hf.wsub) fun g hg => h1.2.2.1 ▸ (hf.fresh α.x g hg hjy hfj).1
    have up : ∀ m B', Function.update f α.x (some (I.K α.x)) m = some B' → (m = α.x ∧ B' = I.K α.x) ∨ (m ≠ α.x ∧ f m = some B') := by
      intro m B' hm
      by_cases e : m = α.x
      · subst e; rw [Function.update_self] at hm; exact Or.inl ⟨rfl, (Option.some.inj hm).symm⟩
      · rw [Function.update_of_ne e] at hm; exact Or.inr ⟨e, hm⟩
    rw [h5, hDS] at hSrc
    refine ⟨Function.update f α.x (some (I.K α.x)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m B hm
      rcases up m B hm with ⟨e, e'⟩ | ⟨_, hm⟩
      · rw [e, e']; exact ⟨Or.inr ⟨hS, α, x, hα, h2, h1, rfl⟩, hjy, Or.inr ⟨hs, rfl⟩⟩
      · exact dq m B (hf.dom m B hm)
    · intro α' x' _ h h'
      rw [hα] at h; cases h; exact Function.update_self ..
    · intro m B hm
      rw [hSrc]
      rcases up m B hm with ⟨_, e'⟩ | ⟨_, hm⟩
      · rw [e', ← h1.2.2.1]; exact hf.wsub.trans subset_union_left
      · exact (hf.sub m B hm).trans subset_union_left
    · rw [hSrc, h4, hT3]; exact subset_union_right
    · intro z g hg hz hfz
      have hzj : z ≠ α.x := by rintro rfl; rw [Function.update_self] at hfz; cases hfz
      rw [Function.update_of_ne hzj] at hfz
      have h := hf.fresh z g hg hz hfz
      refine ⟨?_, fun m B hm => ?_⟩
      · rw [h4, hT3, mem_union]
        rintro (h' | h')
        · exact hzj (uh hg h')
        · exact (mem_J P g).1 (hc.2.2.1 h') z hg
      · rcases up m B hm with ⟨_, e'⟩ | ⟨_, hm⟩
        · rw [e', ← h1.2.2.1]; exact h.1
        · exact h.2 m B hm
    · intro m m' B B' hmm hm hm'
      rcases up m B hm with ⟨e, e'⟩ | ⟨_, hm⟩ <;> rcases up m' B' hm' with ⟨d, d'⟩ | ⟨_, hm'⟩
      · exact absurd (e.trans d.symm) hmm
      · rw [e', ← h1.2.2.1]; exact (hf.wdisj m' B' hm').symm
      · rw [d', ← h1.2.2.1]; exact hf.wdisj m B hm
      · exact hf.disj m m' B B' hmm hm hm'
    · intro m B hm
      rw [h4]
      rcases up m B hm with ⟨_, e'⟩ | ⟨_, hm⟩
      · rw [e']; exact hKT
      · exact hWT B (hf.sub m B hm) fun g hg => (hf.fresh α.x g hg hjy hfj).2 m B hm
end Frame

end Core
end EFX.K4
