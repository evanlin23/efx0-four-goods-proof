import Lean4k.S5.L5_2
/-! # Deliveries whose first mover satisfies the hypothesis `hp` of Lemma 7.8 (Fix D2, D3)

`hp`: if a member of Q⁰ moves, then some member of Q⁰ that moves gets its complete edge or is not locked. `deliver_one` (so `deliver_good`,
`deliver_pair`) gives {t_c, k} to every agent on the way, also to a locked first child, and then `hp` can fail. Here a locked first child
gets its complete edge `E_c = P y`. -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the part of `hp` that concerns one delivery -/
def FM (P : State A G) (f : A → Option (Finset G)) : Prop :=
  (∃ m, f m ≠ none) → ∃ c B, f c = some B ∧ I.InQ0 P c ∧ B ≠ P c ∧ (B = I.E P c ∨ ¬ I.Locked c)

/-- one good of any agent of the zone, with a good first mover -/
theorem deliver_one' (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (z : A) (hz : I.Desc P y z) :
    ∀ h ∈ P z, ∃ f, I.Deliver P y f {h} ∅ ∧ (∀ m, f m ≠ none → I.Desc P m z) ∧ I.FM P f ∧ (z ≠ y → ∃ m, f m ≠ none) := by
  induction hz with
  | refl =>
    intro h hh
    exact ⟨_, I.deliver_cost P y _ _ {h} ∅ (I.deliver_nil P hP y) (empty_subset _)
      (fun g hg => mem_union_left _ (by rw [mem_singleton.1 hg]; exact hh)), by simp, by simp [FM], fun h => absurd rfl h⟩
  | @tail p z hp hc ih =>
    intro h hh
    have hzQ := hc.2.1.1
    have hne : z ≠ y := fun e => I.host_not_Q0 P y hy (e ▸ hc.2.1)
    have ht : I.tq P z ∉ P z := (mem_sdiff.1 (I.tq_mem P z hzQ)).2
    by_cases hL : p = y ∧ I.Locked z
    · -- a locked first child gets its complete edge
      obtain ⟨rfl, hL⟩ := hL
      have hE : I.E P z = P p := by
        rcases hc.2.2.2 with h' | h'
        · exact absurd hL h'.1
        · exact h'.2
      have hd := I.deliver_step P hP p z (fun _ => none) (P p) {h} (I.E P z) ∅ (I.deliver_nil P hP p) rfl (hp.tail hc) hne (Or.inl rfl)
        (by rw [hE]; exact subset_union_left) (singleton_subset_iff.2 hh)
        (disjoint_singleton_right.2 fun hg => (mem_sdiff.1 hg).2 hh)
      refine ⟨_, hd, fun m hm => ?_, fun _ => ⟨z, _, Function.update_self .., hc.2.1, fun e => ?_, Or.inl rfl⟩,
        fun _ => ⟨z, by rw [Function.update_self]; simp⟩⟩
      · by_cases e : m = z
        · subst e; exact Relation.ReflTransGen.refl
        · rw [Function.update_of_ne e] at hm; exact absurd rfl hm
      · exact ht (e ▸ I.tq_mem P z hzQ)
    obtain ⟨f, hd, hf, hFM, hmv⟩ := ih _ (I.child_top P p z hc)
    obtain ⟨k, hk⟩ : ∃ k, (P z).erase h = {k} := card_eq_one.1 (by rw [card_erase_of_mem hh, I.inQ_card P z hzQ])
    have hk' : k ∈ (P z).erase h := by rw [hk]; exact mem_singleton_self k
    have hfz := I.child_fresh P hP p z f hc hf
    refine ⟨_, I.deliver_step P hP y z f _ {h} {I.tq P z, k} ∅ hd hfz (hp.tail hc) hne
      (Or.inr ⟨k, mem_of_mem_erase hk', rfl⟩) ?_ (singleton_subset_iff.2 hh) ?_, fun m hm => ?_, fun _ => ?_,
      fun _ => ⟨z, by rw [Function.update_self]; simp⟩⟩
    · intro g hg
      rcases mem_insert.1 hg with rfl | hg
      · exact mem_union_left _ (mem_singleton_self _)
      · rw [mem_singleton.1 hg]; exact mem_union_right _ (mem_of_mem_erase hk')
    · rw [disjoint_singleton_right]
      intro hg
      rcases mem_insert.1 hg with e | hg
      · exact ht (e ▸ hh)
      · exact ne_of_mem_erase hk' (mem_singleton.1 hg).symm
    · by_cases e : m = z
      · subst e; exact Relation.ReflTransGen.refl
      · rw [Function.update_of_ne e] at hm; exact (hf m hm).tail hc
    · by_cases hpy : p = y
      · refine ⟨z, _, Function.update_self .., hc.2.1, fun e => ht (by rw [← e]; simp), Or.inr fun hl => hL ⟨hpy, hl⟩⟩
      · obtain ⟨c, B, h1, h2⟩ := hFM (hmv hpy)
        have hcz : c ≠ z := by rintro rfl; rw [hfz] at h1; cases h1
        exact ⟨c, B, by rw [Function.update_of_ne hcz]; exact h1, h2⟩

theorem deliver_good' (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (h : G) (hh : h ∈ I.zone P y) :
    ∃ f, I.Deliver P y f {h} ∅ ∧ I.FM P f := by
  obtain ⟨z, hz, hh⟩ := (I.mem_zone P y h).1 hh
  obtain ⟨f, hf, _, h3, _⟩ := I.deliver_one' P hP y hy z hz h hh
  exact ⟨f, hf, h3⟩

theorem deliver_cend' (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) :
    ∃ f, I.Deliver P y f (P (I.cend P y)) ∅ ∧ (I.cend P y ≠ y → f (I.cend P y) = some (I.E P (I.cend P y))) ∧ I.FM P f := by
  by_cases e : I.cend P y = y
  · exact ⟨fun _ => none, by rw [e]; exact I.deliver_nil P hP y, fun h => absurd e h, by simp [FM]⟩
  obtain ⟨f, h1, _, h3⟩ := I.deliver_cend P hP y hy
  have hq := (I.cend_eq_or P hP y).resolve_left e
  refine ⟨f, h1, h3, fun _ => ⟨_, _, h3 e, hq, fun e' => ?_, Or.inl rfl⟩⟩
  have := I.tq_mem P _ hq.1
  exact (mem_sdiff.1 this).2 (e' ▸ this)

/-- options, with a good first mover -/
theorem deliver_option' (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G)
    (h : I.IsOption P y α) : ∃ f, I.Deliver P y f α.T α.D ∧
      (α.path = [] → I.cend P y ≠ y → f (I.cend P y) = some (I.E P (I.cend P y))) ∧ I.FM P f := by
  obtain ⟨_, hD, ⟨hp, hc⟩ | ⟨q, hq, hch, _, _, h, hh, g, hg, hT⟩⟩ := h
  · obtain ⟨f, h1, h3, h4⟩ := I.deliver_cend' P hP y hy
    refine ⟨f, I.deliver_cost P y f _ _ _ h1 (by rw [hD]; exact inter_subset_right) fun g hg => ?_, fun _ => h3, h4⟩
    rcases mem_union.1 (hc.2.2.1 hg) with h' | h'
    · exact mem_union_left _ h'
    · exact mem_union_right _ (by rw [hD]; exact mem_inter.2 ⟨hg, h'⟩)
  · have hd : ∀ (l : List A) (z : A), List.IsChain (I.Child P) (z :: l) → ∀ q ∈ l, I.Desc P z q := by
      intro l
      induction l with
      | nil => intro z _ q hq; simp at hq
      | cons a l ih =>
        intro z hz q hq
        rw [List.isChain_cons_cons] at hz
        rcases List.mem_cons.1 hq with rfl | hq
        · exact Relation.ReflTransGen.single hz.1
        · exact Relation.ReflTransGen.head hz.1 (ih a hz.2 q hq)
    obtain ⟨f, hf, _, h3, _⟩ := I.deliver_one' P hP y hy q
      ((I.desc_cend P hP y).trans (hd _ _ hch q (List.mem_of_getLast? hq))) h hh
    have : α.D = {g} := by
      rw [hD, hT]; ext x; simp only [mem_inter, mem_insert, mem_singleton]
      refine ⟨fun ⟨hx, hx'⟩ => hx.resolve_left fun e => (mem_J P x).1 hx' q (e ▸ hh), fun e => ⟨Or.inr e, e ▸ hg⟩⟩
    refine ⟨f, by rw [this, hT]; exact I.deliver_cost P y f _ _ {g} hf (singleton_subset_iff.2 hg) (Subset.refl _), fun e => ?_, h3⟩
    rw [e] at hq; simp at hq

/-- `deliver_path`, with the complete edge of the last agent of the path -/
theorem deliver_path' (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (g : G) (hg : g ∈ J P) (l : List A) :
    ∀ p, I.Desc P y p → (∃ f, I.Deliver P y f (P p) {g} ∧ ∀ m, f m ≠ none → I.Desc P m p) →
      List.IsChain (I.Child P) (p :: l) → List.IsChain (fun p q => I.E P q ⊆ P p ∪ {g}) (p :: l) →
      ∀ q ∈ l.getLast?, I.InQ0 P q ∧ ∃ f, I.Deliver P y f (P q) {g} ∧ f q = some (I.E P q) := by
  induction l with
  | nil => intro p _ _ _ _ q hq; simp at hq
  | cons z l ih =>
    intro p hp hd h1 h2 q hq
    rw [List.isChain_cons_cons] at h1 h2
    have hc := h1.1
    have hz := hp.tail hc
    have hne : z ≠ y := fun e => I.host_not_Q0 P y hy (e ▸ hc.2.1)
    have key : ∃ f, I.Deliver P y f (P z) {g} ∧ (∀ m, f m ≠ none → I.Desc P m z) ∧ f z = some (I.E P z) := by
      have : ∃ f W, I.Deliver P y f W {g} ∧ I.E P z ⊆ W ∧ ∀ m, f m ≠ none → I.Desc P m p := by
        by_cases hgE : g ∈ I.E P z
        · obtain ⟨f, hf, hf'⟩ := I.deliver_one P hP y hy p hp _ (I.child_top P p z hc)
          refine ⟨f, {I.tq P z} ∪ {g}, I.deliver_cost P y f _ _ {g} hf (singleton_subset_iff.2 hg) (Subset.refl _), ?_, hf'⟩
          have hgt : I.tq P z ≠ g := fun e => (mem_J P g).1 hg p (e ▸ I.child_top P p z hc)
          refine (eq_of_subset_of_card_le (s := {I.tq P z} ∪ {g}) (t := I.E P z) ?_ ?_).ge
          · intro x hx
            rcases mem_union.1 hx with hx | hx <;> rw [mem_singleton.1 hx]
            · exact I.tq_mem P z hc.2.1.1
            · exact hgE
          · rw [I.E_card P z hc.2.1.1, card_union_of_disjoint (disjoint_singleton.2 hgt)]; simp
        · obtain ⟨f, hf, hf'⟩ := hd
          refine ⟨f, _, hf, fun x hx => ?_, hf'⟩
          rcases mem_union.1 (h2.1 hx) with h3 | h3
          · exact h3
          · exact absurd (mem_singleton.1 h3 ▸ hx) hgE
      obtain ⟨f, W, hf, hW, hf'⟩ := this
      refine ⟨_, I.deliver_step P hP y z f W (P z) (I.E P z) {g} hf (I.child_fresh P hP p z f hc hf') hz hne (Or.inl rfl)
        (hW.trans subset_union_left) (Subset.refl _) sdiff_disjoint, fun m hm => ?_, Function.update_self ..⟩
      by_cases e : m = z
      · subst e; exact Relation.ReflTransGen.refl
      · rw [Function.update_of_ne e] at hm; exact (hf' m hm).tail hc
    obtain ⟨f, k1, k2, k3⟩ := key
    cases l with
    | nil => simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hq; subst hq; exact ⟨hc.2.1, f, k1, k3⟩
    | cons z' l' => rw [List.getLast?_cons_cons] at hq; exact ih z hz ⟨f, k1, k2⟩ h1.2 h2.2 q hq

/-- landings, with a good first mover -/
theorem deliver_landing' (P : State A G) (hP : I.Max2 P) (y : A) (hy : I.InS P y ∨ I.InU P y) (α : Arc A G)
    (h : I.IsLanding P y α) : ∃ f, I.Deliver P y f α.T α.D ∧ I.FM P f := by
  obtain ⟨_, _, hT, ⟨_, _, hJ, hD⟩ | ⟨q, hq, hch, ⟨h, hh, g, hg, hK, hD⟩ | ⟨hK, g, hg, hD, hch'⟩⟩⟩ := h
  · obtain ⟨f, h1, _, h4⟩ := I.deliver_cend' P hP y hy
    refine ⟨f, I.deliver_cost P y f _ _ _ h1 (by rw [hD]; exact hJ) fun g hg => ?_, h4⟩
    rw [hT] at hg; rw [hD]
    by_cases h' : g ∈ P (I.cend P y)
    · exact mem_union_left _ h'
    · exact mem_union_right _ (mem_sdiff.2 ⟨hg, h'⟩)
  · rw [hT, hK, hD]
    obtain ⟨f, hf, _, h3, _⟩ := I.deliver_one' P hP y hy q
      ((I.desc_cend P hP y).trans (I.path_desc P _ _ hch q (List.mem_of_getLast? hq)).1) h hh
    exact ⟨f, I.deliver_cost P y f _ _ {g} hf (singleton_subset_iff.2 hg) (Subset.refl _), h3⟩
  · rw [hT, hK, hD]
    obtain ⟨f, h1, h2, _⟩ := I.deliver_cend P hP y hy
    obtain ⟨hq0, f', h3, h4⟩ := I.deliver_path' P hP y hy g hg _ _ (I.desc_cend P hP y)
      ⟨f, I.deliver_cost P y f _ _ {g} h1 (singleton_subset_iff.2 hg) subset_union_left, h2⟩ hch hch' q hq
    refine ⟨f', h3, fun _ => ⟨q, _, h4, hq0, fun e => ?_, Or.inl rfl⟩⟩
    have := I.tq_mem P q hq0.1
    exact (mem_sdiff.1 this).2 (e ▸ this)

/-- the text's D2/D3 along the host imply the hypothesis `hp` of `lemma7_8` -/
theorem hp_of_first (P P' : State A G)
    (hp : ∀ y, I.InQ0 P y → P' y ≠ P y → ∃ o, (I.InS P o ∨ I.InU P o) ∧ P' o ≠ P o ∧ I.Desc P o y ∧
      ∀ x, I.Desc P o x → I.Desc P x y → P' x ≠ P x)
    (hl : ∀ o c, I.InU P o → I.Child P o c → I.Locked c → P' c ≠ P c → P' c = I.E P c) :
    ∀ y, I.InQ0 P y → P' y ≠ P y → ∃ c, I.InQ0 P c ∧ P' c ≠ P c ∧ (P' c = I.E P c ∨ ¬ I.Locked c) := by
  intro y hq hne
  obtain ⟨o, ho, _, hd, hall⟩ := hp y hq hne
  rcases Relation.ReflTransGen.cases_head hd with rfl | ⟨c, hoc, hcy⟩
  · exact absurd hq (I.host_not_Q0 P _ ho)
  have hcne := hall c (Relation.ReflTransGen.single hoc) hcy
  refine ⟨c, hoc.2.1, hcne, ?_⟩
  by_cases hL : I.Locked c
  · left
    rcases ho with ho | ho
    · exfalso
      have hE : I.E P c = P o := (hoc.2.2.2.resolve_left fun h' => h'.1 hL).2
      have h1 := I.E_card P c hoc.2.1.1; have h2 := ho.2.2.1; rw [hE] at h1; omega
    · exact hl o c ho hoc hL hcne
  · exact Or.inr hL

end Core
end EFX.K4
