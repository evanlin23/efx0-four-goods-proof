import Lean4k.S5.Walk
import Lean4k.S5.Moves
import Lean4k.S5.L5_6
import Lean4k.S4.L4_1
/-! # Lemma 5.7: no cycle outside U -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

namespace Frame
variable {I} {P : State A G} {C : A → Option A} (F : I.Frame P C)

/-- the φ of an agent that gets an edge -/
theorem phi_edge (hP : I.TT P) (m : A) (B : Finset G) (h : I.IsEdge m (P m) B) :
    I.phi m (P m) ≤ I.phi m B ∧ (¬ I.KEdge m (P m) B → I.phi m (P m) < I.phi m B) := by
  refine ⟨?_, I.P2 m _ _ (hP.adm m) h⟩
  by_cases hk : I.KEdge m (P m) B
  · exact (I.P2K m _ _ hk).ge
  · exact (I.P2 m _ _ (hP.adm m) h hk).le

/-- a set `W` of agents that `s` maps onto itself gives an improvement -/
theorem no_closed_set (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (hC : I.CSys P C) (W : Finset A)
    (hW : W.Nonempty) (hd : ∀ y ∈ W, I.Dom P y ∧ ¬ I.ZU P y) (hm : ∀ y ∈ W, F.hop y ∈ W) (hs : ∀ y ∈ W, ∃ y' ∈ W, F.hop y' = y) : False := by
  classical
  have uh := fun {g : G} {x y : A} (h : g ∈ P x) (h' : g ∈ P y) => I.unique_holder P hP.valid.toIsState h h'
  have inj : ∀ y ∈ W, ∀ y' ∈ W, F.hop y = F.hop y' → y = y' := by
    have : Set.InjOn F.hop (W : Set A) := injOn_of_surjOn_of_card_le F.hop (fun y hy => hm y hy) (fun y hy => by
      obtain ⟨y', h1, h2⟩ := hs y hy; exact ⟨y', h1, h2⟩) (le_refl _)
    exact fun y hy y' hy' e => this hy hy' e
  choose f hf using F.exists_step hP hC
  have he := fun y hy => F.hop_edge hP h0 hC y (hd y hy).1 (hd y hy).2
  let N : A → A → Finset G → Prop := fun y m B => y ∈ W ∧ ((m = F.hop y ∧ B = F.gv y) ∨ f y m = some B)
  -- an agent with a base from some `f y` is not on the walk
  have offW : ∀ y m B, f y m = some B → m ∉ W := by
    intro y m B h hmW
    rcases ((hf y).dom m B h).2.2 with h' | h'
    · exact I.dom_not_Q0 P hP m (hd m hmW).1 h'.1
    · exact I.dom_not_U P m (hd m hmW).1 (Or.inl h'.1)
  have ffree : ∀ y m B, f y m = some B → I.Free P m := by
    intro y m B h
    rcases ((hf y).dom m B h).2.2 with h' | h'
    · exact (I.lemma4_4a P hP m h'.1.1).1
    · exact h'.1.2.1
  have fcard : ∀ y m B, f y m = some B → B.card ≤ 2 := by
    intro y m B h
    rcases ((hf y).dom m B h).2.2 with ⟨h', e | ⟨k, _, e⟩⟩ | ⟨h', e⟩ <;> rw [e]
    · exact (I.E_card P m h'.1).le
    · exact card_le_two
    · exact (I.K_card m h'.1.1).le
  obtain ⟨P', hst, e1, e2⟩ := I.apply_moves P hP.valid.toIsState N F.Src
    (by
      rintro y m B ⟨hy, ⟨rfl, rfl⟩ | h⟩
      · exact I.edge_sub _ (he y hy).1.1
      · rcases ((hf y).dom m B h).2.2 with ⟨h', e | ⟨k, hk, e⟩⟩ | ⟨h', e⟩ <;> rw [e]
        · exact sdiff_subset
        · intro x hx; rcases mem_insert.1 hx with rfl | hx
          · exact (mem_sdiff.1 (I.tq_mem P m h'.1)).1
          · rw [mem_singleton.1 hx]; exact hP.valid.sub m hk
        · intro x hx; simp only [K, mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          exacts [I.cR m, I.dR m])
    (by
      rintro y m B ⟨hy, ⟨rfl, rfl⟩ | h⟩
      · exact (hf y).gsub
      · exact (hf y).sub m B h)
    (by
      rintro y y' m m' B B' ⟨hy, _⟩ ⟨hy', _⟩ hne
      exact F.src_disj hP hC y y' (hd y hy).1 (hd y' hy').1 hne)
    (by
      rintro y m m' B B' ⟨hy, ⟨rfl, rfl⟩ | h⟩ ⟨_, ⟨e, e'⟩ | h'⟩ hne
      · exact absurd e.symm hne
      · exact ((hf y).gdisj m' B' h').symm
      · rw [e']; exact (hf y).gdisj m B h
      · exact (hf y).disj m m' B B' hne h h')
    (by
      rintro y y' m B B' ⟨hy, ⟨rfl, rfl⟩ | h⟩ ⟨hy', ⟨e, e'⟩ | h'⟩
      · rw [e', inj y hy y' hy' e]
      · exact absurd (hm y hy) (offW _ _ _ h')
      · exact absurd (e ▸ hm y' hy') (offW _ _ _ h)
      · have := F.anc_unique hP y y' m (hd y hy).1 (hd y' hy').1 ((hf y).dom m B h).1 ((hf y').dom m B' h').1
        subst this; exact Option.some.inj (h.symm.trans h'))
    (by
      rintro y m B g x ⟨hy, h⟩ hg hx
      by_cases hxy : x = y
      · subst hxy
        obtain ⟨y', hy', e⟩ := hs x hy
        exact ⟨y', _, hy', Or.inl ⟨e.symm, rfl⟩⟩
      · cases hfx : f y x with
        | some B' => exact ⟨y, B', hy, Or.inr hfx⟩
        | none =>
          exfalso
          have := (hf y).fresh x g hx hxy hfx
          rcases h with ⟨_, rfl⟩ | h
          · exact this.1 hg
          · exact this.2 m B h hg)
  have gt : ∀ y ∈ W, P' (F.hop y) = F.gv y := fun y hy => e1 y _ _ ⟨hy, Or.inl ⟨rfl, rfl⟩⟩
  -- what happens to an agent
  have cs : ∀ m, P' m = P m ∨ ∃ y ∈ W, (m = F.hop y ∧ P' m = F.gv y) ∨ f y m = some (P' m) := by
    intro m
    by_cases h : ∃ y B, N y m B
    · obtain ⟨y, B, hN⟩ := h
      have := e1 y m B hN
      obtain ⟨hy, h⟩ := hN
      exact Or.inr ⟨y, hy, h.imp (fun h => ⟨h.1, this.trans h.2⟩) fun h => this ▸ h⟩
    · push Not at h; exact Or.inl (e2 m h)
  have chW : ∀ y ∈ W, P' y ≠ P y := by
    intro y hy e
    obtain ⟨y', hy', e'⟩ := hs y hy
    have hE := (he y' hy').1.1
    rw [← gt y' hy', e', e] at hE
    obtain ⟨g, hg⟩ := I.edge_nonempty _ _ _ hE
    exact disjoint_left.1 (I.edge_disj _ hE) hg hg
  have frW : ∀ m, P' m ≠ P m → I.Frozen P m → m ∈ W := by
    intro m h hfr
    rcases (cs m).resolve_left h with ⟨y, hy, ⟨e, _⟩ | h'⟩
    · exact e ▸ hm y hy
    · exact absurd hfr (ffree y m _ h')
  have frS : ∀ y, I.Frozen P y → ¬ I.InS P y := fun y h h' => h'.1 h
  have nob : ∀ y, I.Zt P y → P' y ≠ {I.b y} := by
    intro y hz e
    rcases cs y with h | ⟨y', hy', ⟨h, h'⟩ | h⟩
    · rw [e, hz.2] at h; exact I.ne_ab y (singleton_injective h).symm
    · have hE := (he y' hy').1.1
      rw [← h, ← h', e, hz.2] at hE; exact I.no_need_a y _ hE
    · have hz' := I.zt_facts' P y hz
      rcases ((hf y').dom y _ h).2.2 with h' | h'
      · exact hz'.2.1 h'.1.1
      · exact hz'.1 (Or.inl h'.1)
  have hex : I.Exch P P' := by
    refine ⟨hst, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m
      rcases cs m with h | ⟨y, hy, ⟨h, h'⟩ | h⟩
      · exact .same h
      · exact .edge (by rw [h', h]; exact (he y hy).1)
      · rcases ((hf y).dom m _ h).2.2 with ⟨h', e | ⟨k, hk, e⟩⟩ | ⟨h', e⟩
        · exact .edge ⟨(I.tab_edge _ _ _ h'.1).2 e, fun h'' => I.inU_not_Q P _ (Or.inl h''.1) h'.1⟩
        · exact .path k h' hk e
        · exact .soft h' e
    · intro g hg
      by_contra hl
      unfold Loose at hl; push Not at hl
      have : ∃ x, g ∈ P x := by by_contra h; push Not at h; exact hl.1 ((mem_J P g).2 h)
      obtain ⟨x, hx⟩ := this
      have hfr : I.Frozen P x := by by_contra h; exact hl.2 x h hx
      have hne : P' x ≠ P x := fun e => (mem_J P' g).1 hg x (e ▸ hx)
      have hxW := frW x hne hfr
      have := gt x hxW
      rw [(F.not_S x (frS x hfr)).2.1] at this
      exact (mem_J P' g).1 hg _ (this ▸ hx)
    · intro m hne h2 g hg
      obtain ⟨y, hy, h⟩ := (cs m).resolve_left hne
      have hsrc : P' m ⊆ F.Src y := by
        rcases h with ⟨_, h⟩ | h
        · rw [h]; exact (hf y).gsub
        · exact (hf y).sub m _ h
      have hyf : I.Free P y := by
        intro hfr
        have h3 := card_le_card hsrc
        rw [(F.not_S y (frS y hfr)).2.2] at h3
        obtain ⟨g', hg', _⟩ := hfr
        rw [hg', card_singleton] at h3; omega
      rcases F.mem_Src hP hC y g (hsrc hg) with ⟨x, hx, ha⟩ | ⟨hJ, _⟩
      · refine Or.inr ⟨x, ?_, hx⟩
        rcases ha with ha | ⟨_, α, _, _, _, hl, rfl⟩
        · rcases desc_cases ha with rfl | hq
          · exact hyf
          · exact (I.lemma4_4a P hP x hq.1).1
        · exact hl.1.2.1
      · exact Or.inl hJ
    · intro m hne h3
      obtain ⟨y, hy, ⟨h, h'⟩ | h⟩ := (cs m).resolve_left hne
      swap
      · have := fcard y m _ h; omega
      have hyS : I.InS P y := by
        by_contra hS
        rw [h', (F.not_S y hS).2.1] at h3
        rcases (hd y hy).1 with ⟨g, hg, _⟩ | h | h
        · rw [hg] at h3; simp at h3
        · exact hS h
        · have := I.inQ_card P y (I.inH_InQ P y h); omega
      obtain ⟨α, hα, _, _, ⟨h1, _, e3, e4, _⟩ | ⟨h1, x, hx, hc, e3, e4, _⟩⟩ := F.S_cases hP hC y hyS
      · rcases h1.2.2 with ⟨_, hcl⟩ | ⟨_, _, _, _, _, _, _, _, _, e⟩
        · rw [I.cend_one P hP y hyS.2.2.1] at hcl
          exact ⟨y, Or.inl hyS, by rw [h', e4, h, e3]; exact hcl, chW y hy, fun hq => absurd hq.1 (I.inS_not_Q P y hyS)⟩
        · rw [h', e4, e] at h3
          have := card_le_two (a := _) (b := _) |>.trans' h3; omega
      · have hs' := h1.1
        have hcend : I.cend P α.x = α.x := I.cend_one P hP _ (by rw [hs'.2.2]; simp)
        have hcl := hc.2.1
        rw [hcend] at hcl
        refine ⟨α.x, Or.inr ⟨α.x, Or.inl hs', hcend.symm⟩, by rw [h', e4, h, e3]; exact hcl, ?_, fun hq => absurd hq.1 (I.inU_not_Q P _ (Or.inl hs'))⟩
        rw [e1 y α.x _ ⟨hy, Or.inr ((hf y).land α x hyS hα hx)⟩, hs'.2.2]
        exact I.K_ne_single _ hs'.1.1 _
    · intro z hz hL hne
      have hfr : I.Frozen P z := by
        obtain ⟨m, hm', ha⟩ := hL
        exact ⟨_, hz.2, m, ha ▸ I.need_a m _ hm'.2⟩
      have hzW := frW z hne hfr
      obtain ⟨g, hg, hn⟩ := hfr
      have hga : g = I.a z := singleton_injective (hg.symm.trans hz.2)
      have h1 := (F.frz z g hg hn).2.1 (hga ▸ hL)
      have h2 := F.not_S z (frS z ⟨g, hg, hn⟩)
      refine ⟨F.nx z, h1.1, h1.2.trans hga, ?_⟩
      rw [← h2.1, gt z hzW, h2.2.1, hz.2]
    · exact fun y hz e => absurd e (nob y hz)
  have hTT := I.lemma5_6 P P' hP hex fun _ y _ _ hz e => absurd e (nob y hz)
  have hle : ∀ m, I.phi m (P m) ≤ I.phi m (P' m) := by
    intro m
    rcases cs m with h | ⟨y, hy, ⟨h, h'⟩ | h⟩
    · rw [h]
    · rw [h', h]; exact (phi_edge hP.toTT _ _ (he y hy).1.1).1
    · rcases ((hf y).dom m _ h).2.2 with ⟨h', e | ⟨k, hk, e⟩⟩ | ⟨h', e⟩
      · exact (phi_edge hP.toTT _ _ ((I.tab_edge _ _ _ h'.1).2 e)).1
      · rw [e]; exact (I.lemma4_4b m _ h'.1 k hk).2.1
      · have := I.phi_mild m h'.1; rw [e, h'.2.2, this.2.1, this.2.2]
  -- somebody rises
  have hlt : ∃ y ∈ W, ¬ I.KEdge (F.hop y) (P (F.hop y)) (F.gv y) := by
    by_contra hall
    push Not at hall
    obtain ⟨y, hy⟩ := hW
    have hk := hall y hy
    have hk' := hall _ (hm y hy)
    have hnS : ¬ I.InS P (F.hop y) := by
      intro hS
      have h1 := (he y hy).1
      exact h1.2 ⟨⟨hk.1, hS.1, hk.2.1⟩, hk.2.2⟩
    rw [(F.not_S _ hnS).2.1] at hk'
    exact I.K_ne_single _ hk'.1.1 _ (hk'.2.2.symm.trans hk.2.1)
  obtain ⟨y, hy, hk⟩ := hlt
  refine hP.max P' hTT (I.better_of_phi P P' hP.toTT hTT hle (F.hop y) ?_)
  rw [gt y hy]; exact (phi_edge hP.toTT _ _ (he y hy).1.1).2 hk

theorem iter_dom (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (hC : I.CSys P C) (x : A) (hx : I.Dom P x) (k : ℕ)
    (h : ∀ l, l < k → ¬ I.ZU P (F.hop^[l] x)) : I.Dom P (F.hop^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (F.hop_edge hP h0 hC _ (ih fun l hl => h l (by omega)) (h k (by omega))).2.1

theorem no_cycle (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (hC : I.CSys P C) (x : A) (hx : I.Dom P x) (k : ℕ)
    (hk : 0 < k) (h : ∀ l, l < k → ¬ I.ZU P (F.hop^[l] x)) : F.hop^[k] x ≠ x := by
  intro e
  refine F.no_closed_set hP h0 hC ((range k).image fun l => F.hop^[l] x) ⟨x, mem_image.2 ⟨0, mem_range.2 hk, rfl⟩⟩ ?_ ?_ ?_
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    have hl := mem_range.1 hl
    exact ⟨F.iter_dom hP h0 hC x hx l fun i hi => h i (by omega), h l hl⟩
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    have hl := mem_range.1 hl
    simp only [← Function.iterate_succ_apply' F.hop l x]
    by_cases e' : l + 1 = k
    · exact mem_image.2 ⟨0, mem_range.2 hk, by rw [Nat.succ_eq_add_one, e', e]; rfl⟩
    · exact mem_image.2 ⟨l+1, mem_range.2 (by omega), rfl⟩
  · intro y hy
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hy
    have hl := mem_range.1 hl
    cases l with
    | zero =>
      refine ⟨_, mem_image.2 ⟨k-1, mem_range.2 (by omega), rfl⟩, ?_⟩
      simp only [← Function.iterate_succ_apply' F.hop (k-1) x]
      rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hk, e]; rfl
    | succ l => exact ⟨_, mem_image.2 ⟨l, mem_range.2 (by omega), rfl⟩, (Function.iterate_succ_apply' F.hop l x).symm⟩
end Frame

/-- **Lemma 5.7**. The hypothesis `h0` is the one made in the text after 4.9; it holds if `P` has no valid split. -/
theorem lemma5_7 (P : State A G) (hP : I.Max2 P) (h0 : ∀ i, I.Live P i → I.Free P i → P i ≠ ∅) (C : A → Option A) (hC : I.CSys P C)
    (F : I.Frame P C) (x : A) (hx : I.Dom P x) :
    (∀ k, 0 < k → (∀ l, l < k → ¬ I.ZU P (F.hop^[l] x)) → F.hop^[k] x ≠ x) ∧ ∃ n, F.Ends x n ∧ I.InU P n := by
  classical
  refine ⟨F.no_cycle hP h0 hC x hx, ?_⟩
  have hex : ∃ k, I.ZU P (F.hop^[k] x) := by
    by_contra hno
    push Not at hno
    obtain ⟨i, j, hij, e⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => F.hop^[k] x)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm e.symm (by omega)
    refine F.no_cycle hP h0 hC _ (F.iter_dom hP h0 hC x hx i fun l _ => hno l) (j-i) (by omega) (fun l _ => ?_) ?_
    · rw [← Function.iterate_add_apply]; exact hno _
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]; exact e.symm
  refine ⟨F.nx (F.hop^[Nat.find hex] x), ⟨_, _, ⟨rfl, fun l hl => Nat.find_min hex hl⟩, Nat.find_spec hex, rfl⟩, ?_⟩
  obtain ⟨hz, u, hu, ha⟩ := Nat.find_spec hex
  exact ((F.frz _ _ hz.2 ⟨u, ha ▸ I.need_a u _ (I.inU_facts P u hu).2.2.1.2⟩).2.2 ⟨u, hu, ha⟩).1

end Core
end EFX.K4
