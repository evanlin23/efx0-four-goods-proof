import Lean4k.Remaining.KeyGood
/-! # Section 7: Lemma 7.2 (offers that contain `K_f`) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {H : A → Finset G} {X : A → Finset G → Prop}
/-- goods of `Y_v` and of the pile are in no gift of another agent, if `v` is not loaded -/
theorem Loaded.disj_new (h : I.Loaded P F s l H) (hP : I.Valid P) (v : A) (hv : v ∉ l.L) (S₀ : Finset G) (hS : S₀ ⊆ P v ∪ pile P H) (y : A)
    (hy : y ≠ v) : Disjoint S₀ (I.gift P l y) := by
  have h1 := h.load.gift_disj hP v y hy.symm
  rw [gift_frozen hv fun hr => hv (h.load.rel hr)] at h1
  exact (disjoint_union_left.2 ⟨h1, (h.pile_gift y).symm⟩).mono_left hS
/-- among the leaders that are blockers of released agents and have `K_f ⊂ T`, one from which the pointers reach `v` in the fewest steps `n` -/
theorem Ready.last_leader (h : I.Ready P F s l H) (hP : I.Valid P) (v : A) (hv : v ∉ l.L) (hvf : ¬ I.Frozen P v) (hr : ∀ r ∈ l.R, I.Reach P s l r v)
    (T : Finset G) (hex : ∃ r ∈ l.R, I.Leader P (l.x r) ∧ I.K (l.x r) ⊂ T) :
    ∃ r ∈ l.R, I.Leader P (l.x r) ∧ I.K (l.x r) ⊂ T ∧ ∃ n, 1 ≤ n ∧ (∀ i, i < n → I.Act P l ((nx s l)^[i] (l.x r))) ∧ (nx s l)^[n] (l.x r) = v ∧
      ∀ i, i < n → (nx s l)^[i] (l.x r) ∈ l.R → I.Leader P ((nx s l)^[i + 1] (l.x r)) → ¬ I.K ((nx s l)^[i + 1] (l.x r)) ⊂ T := by
  classical
  have hva : ¬ I.Act P l v := fun h' => h'.elim hv hvf
  have hex' : ∃ n, ∃ r ∈ l.R, I.Leader P (l.x r) ∧ I.K (l.x r) ⊂ T ∧ (∀ i, i < n → I.Act P l ((nx s l)^[i] (l.x r))) ∧ (nx s l)^[n] (l.x r) = v := by
    obtain ⟨r, h1, h2, h3⟩ := hex
    obtain ⟨k, h4, h5⟩ := hr r h1
    cases k with
    | zero => exact absurd (h.load.rel h1) (by rw [show r = v from h5]; exact hv)
    | succ k =>
      have e : nx s l r = l.x r := by rw [nx, if_pos (h.load.rel h1)]
      exact ⟨k, r, h1, h2, h3, fun i hi => by have := h4 (i + 1) (by omega); rwa [Function.iterate_succ_apply, e] at this,
        by rwa [Function.iterate_succ_apply, e] at h5⟩
  have h1 := Nat.find_spec hex'
  have h2 := fun k => Nat.find_min (H := hex') (m := k)
  generalize Nat.find hex' = n at h1 h2
  obtain ⟨r, h3, h4, h5, h6, h7⟩ := h1
  refine ⟨r, h3, h4, h5, n, ?_, h6, h7, fun i hi hiR hl hK => ?_⟩
  · by_contra hn
    obtain rfl : n = 0 := by omega
    exact hvf (hP.leader_frozen v (h7 ▸ h4))
  · have e : l.x ((nx s l)^[i] (l.x r)) = (nx s l)^[i + 1] (l.x r) := by
      rw [Function.iterate_succ_apply', nx, if_pos (h.load.rel hiR)]
    refine h2 (n - (i + 1)) (by omega) ⟨_, hiR, by rw [e]; exact hl, by rw [e]; exact hK, fun j hj => ?_, ?_⟩
    · rw [e, ← Function.iterate_add_apply]; exact h6 _ (by omega)
    · rw [e, ← Function.iterate_add_apply, show n - (i + 1) + (i + 1) = n by omega]; exact h7
/-- Lemma 7.2 -/
theorem Ready.spare (h : I.Ready P F s l H) (hF : I.Calm P F) (hs : I.Points P s) (v : A) (hv : v ∉ l.L) (hk : I.Lazy P v ∨ I.Middle P v)
    (hr : ∀ r ∈ l.R, I.Reach P s l r v) (x : A) (T : Finset G) (hT' : I.Tried P F s l X) (hX : X x T) (hx : x ≠ v) (hT : I.Claim x (P x) T) (hsub : T ⊆ P v ∪ pile P H)
    (hc : I.Clean P v T) (hm : I.Middle P v → ¬ P v ⊆ T) (r : A) (hrR : r ∈ l.R) (hf : I.Leader P (l.x r)) : ¬ I.K (l.x r) ⊂ T := fun hKT₀ => by
  classical
  have hN := hF.noGain
  have hP := hN.valid
  have hFS := hF.1.2
  have hvf := (hP.two_goods v hk).1
  have hva : ¬ I.Act P l v := fun h' => h'.elim hv hvf
  obtain ⟨r, hrR, hf, hKT, n, hn, ha, hz, hlast⟩ := h.last_leader hP v hv hvf hr T ⟨r, hrR, hf, hKT₀⟩
  have hfx : nx s l r = l.x r := by rw [nx, if_pos (h.load.rel hrR)]
  generalize l.x r = f at *
  have hJ : pile P H ⊆ J P := fun g hg => ((mem_pile g).1 hg).1
  have hdn := fun S₀ hS y hy => h.disj_new hP v hv S₀ hS y hy
  have hKf := hKT.1.trans hsub
  have hz' : ¬ I.Act P l ((nx s l)^[n] f) := by rw [hz]; exact hva
  have hinj := (h.acyc f).inj n ha
  have hne : ∀ i, i < n → (nx s l)^[i] f ≠ v := fun i hi e => hva (e ▸ ha i hi)
  -- the trade
  obtain ⟨σ, P', hA, ht, h1, h2, h3⟩ := h.load.walk_trade hP hs f v n hn hz ha hinj hvf (I.K f) (hKf.trans (union_subset_union_right hJ))
    ⟨_, .inr (.inr ⟨hf, .inr rfl, rfl⟩)⟩ (fun i hi => hdn _ hKf _ (hne i hi)) (fun h' => by rw [I.card_K] at h'; omega)
    (fun _ h' => by have := I.card_K f; rw [h'] at this; simp at this)
    (fun i _ _ _ hK => by have := card_lt_card hK; rw [I.card_K, I.card_K] at this; omega)
    (fun hmid _ => by
      by_contra hc
      have h4 : (P v ∩ I.K f).card ≤ (P v).card := card_le_card inter_subset_left
      rw [inter_comm] at hc
      have h5 := eq_of_subset_of_card_le (inter_subset_left : P v ∩ I.K f ⊆ P v) (by rw [hmid.2.1]; omega)
      exact hm hmid ((h5 ▸ inter_subset_right : P v ⊆ I.K f).trans hKT.1))
  have hg : I.Follows P l σ (Function.update (I.gift P l) v (I.K f)) := hz ▸ walk_follows (S₀ := I.K f) hz' h1 h2
  have hC := ht.changes hP
  have hσv : σ v ≠ v := (h1 v).2 ⟨n, le_rfl, hz.symm⟩
  have hσf : σ f ≠ f := (h1 f).2 ⟨0, by omega, rfl⟩
  have hfv : f ≠ v := hne 0 (by omega)
  have hSy : ∀ y, y ≠ v → Function.update (I.gift P l) v (I.K f) y = I.gift P l y := fun y hy => Function.update_of_ne hy _ _
  have hσ' : ∀ y, y ≠ v → σ y ≠ y → I.Act P l y ∧ σ y = nx s l y := fun y hy hσ => by
    obtain ⟨i, hi, rfl⟩ := (h1 y).1 hσ
    have hi : i < n := lt_of_le_of_ne hi fun e => hy (by rw [e, hz])
    exact ⟨ha i hi, by rw [h2 i hi, Function.iterate_succ_apply']⟩
  have hP'f : P' f = I.K f := by
    rw [ht.holding hN (hT'.still hA) f hσf, show σ.symm f = v by rw [Equiv.symm_apply_eq]; exact h3.symm, Function.update_self]
  obtain ⟨hlv, hP'v⟩ : I.Lazy P v ∧ P' v = {I.a v} := by
    have h4 := hP.two_goods v hk
    rcases ht.kinds hN (hT'.still hA) v hσv with h' | ⟨h' | h', -, h5, -⟩ | h'
    · have := h'.1.card; omega
    · have := h'.1.2.2; omega
    · exact ⟨h', h5⟩
    · have := h'.1.1.2.2; omega
  -- a full agent is not in the trade
  have hout : ∀ m x' T', F m = some (x', T') → σ m = m := fun m x' T' hm' => by
    by_contra hσ
    obtain ⟨h4, h5, h6, h7⟩ := h.load.full m x' T' hm'
    have hmv : m ≠ v := fun e => hv (e ▸ h4)
    obtain ⟨h8, h9⟩ := hg m h4 hσ
    rw [gift_load h4 h5] at h9
    have hc' := h.load.claim m h4
    have h10 := hP.two m (h.load.not_frozen hP m h4) _ _ hc' (h.load.sub m h4)
    have h11 := (ht.full_two hN (hT'.still hA) m hσ (by rw [h8, h9]; exact hc') (by rw [h9]; exact h10)).2
    rcases hFS.kind m x' T' hm' with h' | h'
    · have h12 := hFS.lazy m x' T' hm' h'
      have h13 := I.card_K (σ m)
      rw [← h11, h9, h7] at h13; omega
    · exact ht.not_middle hN (hT'.still hA) m hσ h'
  -- if a leader of the trade other than `f` falls, then it receives from a released agent
  have hfall : ∀ w, σ w ≠ w → w ≠ f → I.Falls P P' w → σ.symm w ≠ v ∧ I.Act P l (σ.symm w) ∧ σ.symm w ∈ l.R ∧ nx s l (σ.symm w) = w ∧
      (P' w = {I.b w} → I.gift P l (σ.symm w) = {I.b w}) := fun w hσ hwf h' => by
    have hyv : σ.symm w ≠ v := fun e => hwf (by rw [Equiv.symm_apply_eq, h3] at e; exact e)
    obtain ⟨h4, h5⟩ := hσ' _ hyv (ht.symm_ne w hσ)
    rw [Equiv.apply_symm_apply] at h5
    have h6 := ht.holding hN (hT'.still hA) w hσ
    rw [hSy _ hyv] at h6
    refine ⟨hyv, h4, h.load.gift_rel_of hP hs _ h4 (h5 ▸ h'.1) ?_, h5.symm, fun e => h6 ▸ e⟩
    rw [← h5, ← h6]; exact h'.2
  have hgF : ∀ m x' T', F m = some (x', T') → I.gift P l m = T' ∧ m ≠ v := fun m x' T' hm' => by
    obtain ⟨h4, h5, -, h7⟩ := h.load.full m x' T' hm'
    exact ⟨by rw [gift_load h4 h5, h7], fun e => hv (e ▸ h4)⟩
  -- the old full agents
  have hkeep : I.FullSys P' F := by
    refine ht.keep hN (hT'.still hA) hFS (fun m x' T' hm' => ⟨hout m x' T' hm', fun y hy => ?_⟩) (fun j hj hsj => ?_) (fun w hσ hl hb m x' T' hm' => ?_)
    · obtain ⟨e, h4⟩ := hgF m x' T' hm'
      rw [← e]
      by_cases hyv : y = v
      · rw [hyv, Function.update_self]; exact hdn _ hKf m h4
      · rw [hSy y hyv]; exact h.load.gift_disj hP y m fun e => hy (e ▸ hout m x' T' hm')
    · -- a soft agent of the trade: the agent before it lands on it
      obtain ⟨hR, h4⟩ := h.load.land_soft hN ht (hT'.still hA) hg j (h.small j hsj.1) hsj hj
      obtain ⟨v₁, hv₁⟩ := h.load.walk hR
      obtain ⟨k, k1, k2, k3⟩ := h4 v₁ hv₁
      obtain ⟨b, b1, b2, -⟩ := hv₁.2 r hrR
      obtain ⟨i, i1, i2⟩ := (h1 j).1 hj
      have hi0 : i ≠ 0 := fun e => by rw [e] at i2; exact hf.not.2.2.2 (by rw [show f = j from i2.symm]; exact hsj)
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      -- both parts of the walk from `v₁` come to `j`, so they are the same
      have ef : (nx s l)^[b + 1] v₁ = f := by rw [Function.iterate_succ_apply', b2, hfx]
      have ej : (nx s l)^[(i + 1) + (b + 1)] v₁ = j := by rw [Function.iterate_add_apply, ef, i2]
      have hact : ∀ q, q < (i + 1) + (b + 1) → I.Act P l ((nx s l)^[q] v₁) := fun q hq => by
        rcases lt_trichotomy q b with h5 | h5 | h5
        · exact b1 q h5
        · rw [h5, b2]; exact .inl (h.load.rel hrR)
        · have := ha (q - (b + 1)) (by omega)
          rwa [← ef, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)] at this
      have hkj : k + 1 = (i + 1) + (b + 1) := by
        have hj1 : I.Act P l j := .inl (h.small j hsj.1)
        have hact' : ∀ q, q < max (k + 1) ((i + 1) + (b + 1)) → I.Act P l ((nx s l)^[q] v₁) := fun q hq => by
          rcases lt_max_iff.1 hq with h5 | h5
          exacts [k1 q (by omega), hact q h5]
        exact (h.acyc v₁).inj _ hact' _ _ (le_max_left _ _) (le_max_right _ _) (k2.trans ej.symm)
      have ep : (nx s l)^[k] v₁ = (nx s l)^[i] f := by
        rw [← ef, ← Function.iterate_add_apply]; congr 1; omega
      rw [ep] at k3
      have hin : i < n := by omega
      have eσ : σ.symm j = (nx s l)^[i] f := by rw [Equiv.symm_apply_eq, h2 i hin]; exact i2
      rw [eσ, hSy _ (hne i hin), gift_load k3.1 k3.2.1, h.load.land_eq hP _ j k3]
    · have hwf : w ≠ f := fun e => by
        have := I.card_K f; rw [e, hP'f] at hb; rw [hb] at this; simp at this
      obtain ⟨h4, h5, h6, h7, h8⟩ := hfall w hσ hwf ⟨hl, .inl hb⟩
      have := (h.load.gift_T4 hP hs _ h5 (h7.symm ▸ hl) (by rw [h7]; exact h8 hb)).1 m
      rwa [h7, (hgF m x' T' hm').1] at this
  -- the agent `x` is not in the trade
  have hT3 : T.card = 3 ∧ P x = {I.a x} := by
    have h4 := I.claim_hold x _ _ (hP.hold x) hT
    have h5 := card_lt_card hKT
    rw [I.card_K] at h5
    have h6 : T.card = 3 := by have := h4.2.1; omega
    exact ⟨h6, h4.2.2.1 h6⟩
  have hxσ : σ x = x := by
    by_contra hσ
    have hlx : I.Falls P P' x := by
      rcases ht.kinds hN (hT'.still hA) x hσ with h' | ⟨h' | h', -⟩ | h'
      · exact h'
      · have := h'.2.2; rw [hT3.2] at this; exact absurd (singleton_injective this) (I.ne_ab x)
      · have := I.card_K x; rw [← h'.2, hT3.2] at this; simp at this
      · have := h'.1.2.2; rw [hT3.2] at this; exact absurd (singleton_injective this) (I.ne_ab x)
    obtain ⟨r', h4, h5⟩ : ∃ r' ∈ l.R, nx s l r' = x := by
      by_cases hxf : x = f
      · exact ⟨r, hrR, hfx.trans hxf.symm⟩
      · obtain ⟨-, -, h6, h7, -⟩ := hfall x hσ hxf hlx
        exact ⟨_, h6, h7⟩
    have h6 := (h.load.key r' h4).2
    rw [show l.x r' = x by rw [← h5, nx, if_pos (h.load.rel h4)], hlx.1.key] at h6
    rcases mem_union.1 (hsub (hlx.1.claim T hT).1) with h7 | h7
    · exact hv (hP.toIsState.uniq h6 h7 ▸ h.load.rel h4)
    · exact (mem_J _).1 (hJ h7) r' h6
  have hP'x : P' x = P x := ht.rest x hxσ
  -- the new full agent `f`
  have hFf : F f = none := by
    by_contra h'
    obtain ⟨⟨x', T'⟩, h'⟩ := Option.ne_none_iff_exists'.1 h'
    exact (hFS.kind f x' T' h').elim hf.not.2.2.1 hf.not.2.1
  obtain ⟨e, heT, heK⟩ := exists_of_ssubset hKT
  have hTe : T = insert e (I.K f) := (eq_of_subset_of_card_le (insert_subset heT hKT.1) (by rw [card_insert_of_notMem heK, I.card_K]; omega)).symm
  refine hT'.spare hA x T hX hFf (hkeep.add f x T hFf (.inl ⟨hf.1, hP'f⟩) (fun e => hσf (e ▸ hxσ)) (by rw [hP'x]; exact hT)
    (.inr ⟨e, ?_, by rw [hP'f]; exact hTe⟩) (fun y T' hy hT' hlt => ?_)
    (fun m x' T' hm' => by obtain ⟨e, h4⟩ := hgF m x' T' hm'; rw [← e]; exact hdn T hsub m h4) (fun _ => hT3.1)
    (fun h' => absurd (show I.Lazy P' f from ⟨hf.1, hP'f⟩) fun h'' => h''.not_middle h'))
  · refine (ht.J_iff hN (hT'.still hA) e).2 ⟨fun y hy hey => ?_, fun y hy hey => ?_⟩
    · rcases mem_union.1 (hsub heT) with h4 | h4
      · exact hσv (hP.toIsState.uniq hey h4 ▸ hy)
      · exact (mem_J e).1 (hJ h4) y hey
    · by_cases hyv : y = v
      · rw [hyv, Function.update_self] at hey; exact heK hey
      · rw [hSy y hyv] at hey; exact disjoint_left.1 (hdn T hsub y hyv) heT hey
  · have hTJ : T ⊆ P v ∪ J P := hsub.trans (union_subset_union_right hJ)
    by_cases hyv : y = v
    · subst hyv
      rw [hP'v] at hT'
      have h4 := I.claim_hold y _ _ (.inr (.inl ⟨_, I.aR y, rfl⟩)) hT'
      have h5 : 4 < I.score y T' := by
        rcases h4.2.2.2 with h' | ⟨_, h', -⟩
        · rwa [I.score_a] at h'
        · exact absurd (singleton_injective h') (I.ne_ab y)
      have h6 := (hN.own.three hP y T' hvf (hlt.1.trans hTJ) h4.1 (by rw [hlv.2, I.score_K y hlv.1]; omega)).1
      have := card_lt_card hlt; omega
    · obtain ⟨h4, h5, h6⟩ := hC.clean hP v hvf T hTJ hc y T' hyv hT' hlt
      have hσy : σ y ≠ y := fun e => by
        rw [ht.rest y e, h4.2.1] at h5; exact I.ne_ab y (singleton_injective h5)
      obtain ⟨h7, h8, h9, h10, -⟩ := hfall y hσy hy ⟨h4, .inl h5⟩
      obtain ⟨i, i1, i2⟩ := (h1 _).1 (ht.symm_ne y hσy)
      have i1 : i < n := lt_of_le_of_ne i1 fun e => h7 (by rw [i2, e, hz])
      rw [i2] at h9 h10
      have := hlast i i1 h9
      rw [Function.iterate_succ_apply', h10] at this
      exact this h4 (h6 ▸ hlt)

end Core
end EFX.K4
