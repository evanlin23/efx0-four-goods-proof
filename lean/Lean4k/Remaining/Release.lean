import Lean4k.Remaining.Offer
import Lean4k.Remaining.KeyGood
/-! # Section 7: Step 3 of Proposition 7.4: the agent that is released -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- `v` is loaded with the blocker `x` and the offer `T` -/
def Ld.add (l : Ld A G) (v x : A) (T : Finset G) : Ld A G :=
  { l with L := insert v l.L, x := Function.update l.x v x, T := Function.update l.T v T }

/-- `m` is the agent before the first agent `w ∈ W` after `v` on the walk from `v`; there are `n` steps from `v` to `m` -/
structure Before (P : State A G) (F : Sys A G) (s : A → A) (l' : Ld A G) (v m w : A) (n : ℕ) : Prop where
  act : ∀ i, i ≤ n → I.Act P l' ((nx s l')^[i] v)
  eq_m : (nx s l')^[n] v = m
  eq_w : (nx s l')^[n + 1] v = w
  inW : I.InW P F w
  first : ∀ i, 1 ≤ i → i ≤ n → ¬ I.InW P F ((nx s l')^[i] v)

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {H : A → Finset G} {X : A → Finset G → Prop}
/-- the pointers after `v` is loaded -/
theorem add_nx (l : Ld A G) (v x : A) (T : Finset G) : nx s (l.add v x T) v = x ∧ ∀ y, y ≠ v →
    nx s (l.add v x T) y = nx s l y ∧ (I.Act P (l.add v x T) y ↔ I.Act P l y) := by
  refine ⟨by simp [nx, Ld.add], fun y hy => ⟨?_, ?_⟩⟩
  · by_cases hl : y ∈ l.L <;> simp [nx, Ld.add, hl, hy]
  · simp [Act, Ld.add, hy]
theorem add_act (l : Ld A G) (v x : A) (T : Finset G) : I.Act P (l.add v x T) v := .inl (mem_insert_self _ _)
theorem add_old {l : Ld A G} {v y : A} (x : A) (T : Finset G) (hy : y ≠ v) : (l.add v x T).x y = l.x y ∧ (l.add v x T).T y = l.T y :=
  ⟨Function.update_of_ne hy _ _, Function.update_of_ne hy _ _⟩
theorem add_new (l : Ld A G) (v x : A) (T : Finset G) : (l.add v x T).x v = x ∧ (l.add v x T).T v = T :=
  ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩
theorem Loaded.reach_add (_h : I.Loaded P F s l H) {v : A} (x : A) (T : Finset G) (hv : ¬ I.Act P l v) {y z : A} (hr : I.Reach P s l y z) :
    I.Reach P s (l.add v x T) y z := WReach.mono hv (add_nx (I := I) l v x T).2 hr
/-- a frozen agent that points to a low agent is a leader -/
theorem Points.leader (hs : I.Points P s) (hP : I.Valid P) (y : A) (hy : I.Frozen P y) (h : I.Lazy P (s y) ∨ I.Soft P (s y)) : I.Leader P y := by
  obtain ⟨g, hg, -⟩ := id hy
  have h1 := (hs y hy).1
  have h2 : I.Low P (s y) ∧ P y = {I.a (s y)} := by
    rcases h with h | h
    · exact ⟨h.low, (h.claim _).1 h1⟩
    · refine ⟨h.low, ((h.claim _).1 h1).resolve_right fun e => ?_⟩
      have := I.card_K (s y); rw [← e, hg] at this; simp at this
  obtain ⟨z, h3, h4⟩ := hP.low_leader _ h2.1
  have : z = y := hP.toIsState.uniq (g := I.a z) (by rw [h3.2.1]; simp) (by rw [h2.2, h4]; simp)
  exact this ▸ h3
/-- by Step 2 no walk returns to an agent after `v` is loaded -/
theorem Ready.add_acyc (h : I.Ready P F s l H) (hF : I.Calm P F) (v x : A) (T : Finset G) (hv : v ∉ l.L) (hk : I.Lazy P v ∨ I.Middle P v)
    (hx : ¬ I.Reach P s l x v) : I.Acyc P s (l.add v x T) := by
  have hva : ¬ I.Act P l v := fun h' => h'.elim hv (hF.1.1.two_goods v hk).1
  have h1 := add_nx (I := I) (P := P) (s := s) l v x T
  exact WStops.add h.acyc hva h1.2 (add_act l v x T) (by rw [h1.1]; exact hx)
/-- the blocker of a loaded agent claims at least two goods, so it is not lazy -/
theorem Ready.add_kind (h : I.Ready P F s l H) (hP : I.Valid P) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (x : A) (U : Finset G) (g : G) (T : Finset G) (ho : I.Offer P F H v x U g T) (y : A) (hy : I.Act P (l.add v x T) y) :
    (∃ T', I.Claim (nx s (l.add v x T) y) (P (nx s (l.add v x T) y)) T') ∧ (I.Lazy P (nx s (l.add v x T) y) → y ≠ v ∧ I.Leader P y) := by
  have h1 := add_nx (I := I) (P := P) (s := s) l v x T
  by_cases hyv : y = v
  · subst hyv
    rw [h1.1]
    refine ⟨⟨T, ho.claim⟩, fun hl => ?_⟩
    have := ho.two; rw [(hl.claim T).1 ho.claim] at this; simp at this
  · obtain ⟨e, h2⟩ := h1.2 y hyv
    rw [e]
    have hy := h2.1 hy
    refine ⟨(h.load.next_kind hP hs y hy).2.1, fun hl => ⟨hyv, ?_⟩⟩
    by_cases hyl : y ∈ l.L
    · exfalso
      rw [nx, if_pos hyl] at hl
      have hc := h.load.claim y hyl
      have := hP.two y (h.load.not_frozen hP y hyl) _ _ hc (h.load.sub y hyl)
      rw [(hl.claim _).1 hc] at this; simp at this
    · rw [nx, if_neg hyl] at hl
      exact hs.leader hP y (hy.resolve_left hyl) (.inl hl)
/-- the end `v'` of the walk from `v` is a lazy agent or a middle agent that is not loaded -/
theorem Ready.add_end (h : I.Ready P F s l H) (hF : I.Calm P F) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (hk : I.Lazy P v ∨ I.Middle P v) (x : A) (U : Finset G) (g : G) (T : Finset G) (ho : I.Offer P F H v x U g T)
    (hx : ¬ I.Reach P s l x v) :
    ∃ v', v' ∉ (l.add v x T).L ∧ (I.Lazy P v' ∨ I.Middle P v') ∧ I.Reach P s (l.add v x T) v v' := by
  have hP := hF.1.1
  obtain ⟨v', h1, h2⟩ := (h.add_acyc hF v x T hv hk hx v).end
  refine ⟨v', fun h' => h2 (.inl h'), ?_, h1⟩
  obtain ⟨n, h3, h4⟩ := h1
  cases n with
  | zero => exact absurd (show I.Act P (l.add v x T) v from add_act l v x T) (by rw [← show v = v' from h4] at h2; exact h2)
  | succ n =>
    rw [Function.iterate_succ_apply'] at h4
    obtain ⟨⟨T', hT'⟩, -⟩ := h.add_kind hP hs v hv x U g T ho _ (h3 n (by omega))
    rw [h4] at hT'
    rcases hP.kinds v' T' hT' with h' | h' | h'
    · exact absurd (.inr h') h2
    · by_cases e : v' = v
      · exact absurd (add_act l v x T) (by rw [e] at h2; exact h2)
      · exact absurd (.inl (mem_insert_of_mem (h.small v' h'))) h2
    · exact h'
/-- there is an agent of `W` after `v` on the walk from `v` -/
theorem Ready.before (h : I.Ready P F s l H) (hF : I.Calm P F) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (hk : I.Lazy P v ∨ I.Middle P v) (x : A) (U : Finset G) (g : G) (T : Finset G) (ho : I.Offer P F H v x U g T)
    (hx : ¬ I.Reach P s l x v) : ∃ m w n, I.Before P F s (l.add v x T) v m w n := by
  classical
  have hP := hF.1.1
  obtain ⟨v', h1, h2, N, h3, h4⟩ := h.add_end hF hs v hv hk x U g T ho hx
  have hex : ∃ j, 1 ≤ j ∧ j ≤ N ∧ I.InW P F ((nx s (l.add v x T))^[j] v) := by
    have hN : N ≠ 0 := fun e => by
      rw [e] at h4; exact h1 (by rw [← show v = v' from h4]; exact mem_insert_self _ _)
    rcases h2 with h2 | h2
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      have h5 := h.add_kind hP hs v hv x U g T ho _ (h3 n (by omega))
      rw [← Function.iterate_succ_apply' (nx s (l.add v x T)), h4] at h5
      obtain ⟨h6, h7⟩ := h5.2 h2
      exact ⟨n, Nat.one_le_iff_ne_zero.2 fun e => h6 (by rw [e]; rfl), by omega, .inl h7⟩
    · refine ⟨N, by omega, le_rfl, .inr ⟨by rw [h4]; exact h2, ?_⟩⟩
      rw [h4]
      by_contra h'
      obtain ⟨⟨x', T'⟩, h'⟩ := Option.ne_none_iff_exists'.1 h'
      exact h1 (mem_insert_of_mem (h.load.full v' x' T' h').1)
  have h5 := Nat.find_spec hex
  have h6 := fun k => Nat.find_min (H := hex) (m := k)
  generalize Nat.find hex = j at h5 h6
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact ⟨_, _, n, fun i hi => h3 i (by omega), rfl, rfl, h5.2.2, fun i h7 h8 h9 => h6 i (by omega) ⟨h7, by omega, h9⟩⟩
/-- either `m = v` or `m` is small; `m` is loaded and was not released before; its offer contains the key good of `w`, and it is in `Y_m` -/
theorem Ready.before_facts (h : I.Ready P F s l H) (hF : I.Calm P F) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (hk : I.Lazy P v ∨ I.Middle P v) (hr : ∀ r ∈ l.R, I.Reach P s l r v) (x : A) (U : Finset G) (g : G) (T : Finset G)
    (ho : I.Offer P F H v x U g T) (hTr : I.Tried P F s l X) (_ : X x T) (hx : ¬ I.Reach P s l x v) (m w : A)
    (n : ℕ) (hb : I.Before P F s (l.add v x T) v m w n) :
    m ∈ (l.add v x T).L ∧ (l.add v x T).x m = w ∧ (m = v ∨ (m ∈ l.L ∧ I.Small P m)) ∧ m ∉ l.R ∧ I.key P w ∈ P m ∧
      (I.Middle P v → P v ⊆ T → m = v) := by
  classical
  have hN := hF.noGain
  have hP := hN.valid
  have hvf := (hP.two_goods v hk).1
  have hva : ¬ I.Act P l v := fun h' => h'.elim hv hvf
  have hJ : pile P H ⊆ J P := fun g hg => ((mem_pile g).1 hg).1
  have hsub : T ⊆ P v ∪ pile P H := ho.sub.trans (union_subset_union_right ho.pile)
  have hnx := add_nx (I := I) (P := P) (s := s) l v x T
  have hac := h.add_acyc hF v x T hv hk hx
  have hW : I.Leader P w ∨ I.Middle P w := hb.inW.imp id fun h' => h'.1
  have hmA : I.Act P (l.add v x T) m := hb.eq_m ▸ hb.act n le_rfl
  have hmw : nx s (l.add v x T) m = w := by rw [← hb.eq_m, ← Function.iterate_succ_apply' (nx s (l.add v x T))]; exact hb.eq_w
  have hvm : I.Reach P s (l.add v x T) v m := ⟨n, fun i hi => hb.act i hi.le, hb.eq_m⟩
  -- `m` is loaded
  have hmL : m ∈ (l.add v x T).L := by
    by_contra h'
    have hmf := hmA.resolve_left h'
    obtain ⟨g', hg', -⟩ := id hmf
    rw [nx, if_neg h'] at hmw
    have := (hs m hmf).1
    rw [hmw, hg'] at this
    exact hP.no_want w hW g' this
  have hmx : (l.add v x T).x m = w := by rwa [nx, if_pos hmL] at hmw
  have hmv : m = v ∨ (m ∈ l.L ∧ I.Small P m) := by
    by_cases hmv : m = v
    · exact .inl hmv
    · have hml : m ∈ l.L := (mem_insert.1 hmL).resolve_left hmv
      have hn : n ≠ 0 := fun e => hmv (by rw [← hb.eq_m, e]; rfl)
      have hnW : ¬ I.InW P F m := hb.eq_m ▸ hb.first n (by omega) le_rfl
      refine .inr ⟨hml, ?_⟩
      rcases h.load.kind m hml with h' | h' | h'
      · exact h'
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        have h5 := h.add_kind hP hs v hv x U g T ho _ (hb.act k (by omega))
        rw [← Function.iterate_succ_apply' (nx s (l.add v x T)), hb.eq_m] at h5
        obtain ⟨h6, h7⟩ := h5.2 h'
        exact absurd (.inl h7) (hb.first k (Nat.one_le_iff_ne_zero.2 fun e => h6 (by rw [e]; rfl)) (by omega))
      · exfalso
        obtain ⟨⟨x', T'⟩, hF'⟩ := Option.ne_none_iff_exists'.1 fun h'' => hnW (.inr ⟨h', h''⟩)
        have h5 := hF.1.2.middle m x' T' hF' h'
        rw [← (h.load.full m x' T' hF').2.2.1, ← (add_old x T hmv).1, hmx] at h5
        rcases hb.inW with h6 | ⟨h6, h7⟩
        · exact h5.1 h6
        · have := h5.2 h6; change (F w).isSome = true at this; rw [h7] at this; simp at this
  have hmR : m ∉ l.R := fun h' => by
    have h5 := h.reach_add x T hva (hr m h')
    exact hv ((h5.antisymm hvm (hac m)) ▸ h.load.rel h')
  refine ⟨hmL, hmx, hmv, hmR, ?_, fun h1 h2 => ?_⟩
  · -- the key good
    have hTm : I.Claim w (P w) ((l.add v x T).T m) ∧ (l.add v x T).T m ⊆ P m ∪ J P ∧ (P m).card ≤ 2 := by
      rcases hmv with rfl | ⟨h5, h6⟩
      · rw [(add_new l m x T).1] at hmx
        rw [(add_new l m x T).2, ← hmx]
        exact ⟨ho.claim, hsub.trans (union_subset_union_right hJ), (hP.two_goods m hk).2.le⟩
      · have hne : m ≠ v := fun e => hv (e ▸ h5)
        rw [(add_old x T hne).1] at hmx
        rw [(add_old x T hne).2, ← hmx]
        exact ⟨h.load.claim m h5, h.load.sub m h5, h6.2.2.trans (by omega)⟩
    have hkey := hP.key_mem w hW _ hTm.1
    refine (mem_union.1 (hTm.2.1 hkey)).resolve_right fun hkJ => ?_
    rcases hW with hW | hW
    swap
    · exact hN.own.key hP w hW hkJ
    rw [hW.key] at hkJ
    have hwv : I.Reach P s l w v → False := fun h5 => by
      have h6 := h.reach_add x T hva h5
      have h7 : I.Reach P s (l.add v x T) v w := by have := WReach.step hvm hmA; rwa [hmw] at this
      have := h6.antisymm h7 (hac w)
      exact hk.elim (this ▸ hW).not.2.2.1 (this ▸ hW).not.2.1
    have hdisj : ∀ z, z ≠ m → z ≠ v → Disjoint ((l.add v x T).T m) (I.gift P l z) := fun z hz hz' => by
      rcases hmv with rfl | ⟨h5, h6⟩
      · rw [(add_new l m x T).2]; exact h.disj_new hP m hv T hsub z hz
      · rw [(add_old x T fun e : m = v => hv (e ▸ h5)).2, ← gift_load (I := I) (P := P) h5 hmR]
        exact h.load.gift_disj hP m z hz.symm
    refine h.key_good hF hTr hs w hW (fun z h5 h6 => hwv (h5.trans (hr z h6))) m hTm.2.2 _ hTm.1 hTm.2.1 (fun z h5 h6 => ?_) (fun m' x' T' hF' => ?_) hkJ
    · refine hdisj z (fun e => ?_) fun e => hva (e ▸ h6)
      have h7 := h.reach_add x T hva h5
      rw [e] at h7
      have h8 : I.Reach P s (l.add v x T) m w := by have := (WReach.refl (f := nx s (l.add v x T)) (act := I.Act P (l.add v x T)) m).step hmA; rwa [hmw] at this
      have h9 := h7.antisymm h8 (hac w)
      exact absurd (h9 ▸ hmA) fun h' => h'.elim (fun h' => by
        rcases mem_insert.1 h' with h' | h'
        · exact hk.elim (h' ▸ hW).not.2.2.1 (h' ▸ hW).not.2.1
        · exact h.load.not_frozen hP w h' (hP.leader_frozen w hW)) fun _ => by
          have h10 := h9 ▸ hmL
          rcases mem_insert.1 h10 with h' | h'
          · exact hk.elim (h' ▸ hW).not.2.2.1 (h' ▸ hW).not.2.1
          · exact h.load.not_frozen hP w h' (hP.leader_frozen w hW)
    · obtain ⟨h5, h6, -, h8⟩ := h.load.full m' x' T' hF'
      have h9 := hdisj m' (fun e => ?_) fun e => hv (e ▸ h5)
      · rwa [gift_load h5 h6, h8] at h9
      · rcases hmv with h' | ⟨-, h'⟩
        · exact hv (h' ▸ e ▸ h5)
        · have := (hP.two_goods m' (hF.1.2.kind m' x' T' hF')).2; have := h'.2.2; rw [e] at *; omega
  · have h3 := ho.covers h1 h2
    have hn : n = 0 := by
      by_contra hn
      exact hb.first 1 le_rfl (by omega) (by rw [show (nx s (l.add v x T))^[1] v = x from hnx.1]; exact h3)
    rw [← hb.eq_m, hn]; rfl

end Core
end EFX.K4
