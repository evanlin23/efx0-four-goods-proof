import Lean4k.Remaining.Release
/-! # Section 7: Proposition 7.4 -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- the loading after Step 3: `v` is loaded, and `m` is released -/
def Ld.release (l : Ld A G) (m : A) : Ld A G := { l with R := insert m l.R }
/-- Step 4: `v` stores `U ∖ {g}`, and `m` stores `g` if it is not `v` -/
def give (H : A → Finset G) (v m : A) (U : Finset G) (g : G) : A → Finset G :=
  Function.update (Function.update H m {g}) v (U.erase g)

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G} {H : A → Finset G} {X : A → Finset G → Prop}
/-- (L1) for the offers after `v` is loaded -/
theorem Ready.add_disj (h : I.Ready P F s l H) (hP : I.Valid P) (v : A) (hv : v ∉ l.L) (x : A) (T : Finset G) (hT : T ⊆ P v ∪ pile P H)
    (y z : A) (hy : y ∈ insert v l.L) (hz : z ∈ insert v l.L) (hyR : y ∉ l.R) (hzR : z ∉ l.R) (hyz : y ≠ z) :
    Disjoint ((l.add v x T).T y) ((l.add v x T).T z) := by
  have hne : ∀ y ∈ l.L, y ≠ v := fun y hy e => hv (e ▸ hy)
  have h1 : ∀ z ∈ l.L, z ∉ l.R → Disjoint T (l.T z) := fun z hz hzR => by
    rw [← gift_load (I := I) (P := P) hz hzR]; exact h.disj_new hP v hv T hT z (hne z hz)
  rcases mem_insert.1 hy with e1 | hy' <;> rcases mem_insert.1 hz with e2 | hz'
  · exact absurd (e1.trans e2.symm) hyz
  · rw [e1, (add_new l v x T).2, (add_old x T (hne z hz')).2]; exact h1 z hz' hzR
  · rw [e2, (add_new l v x T).2, (add_old x T (hne y hy')).2]; exact (h1 y hy' hyR).symm
  · rw [(add_old x T (hne y hy')).2, (add_old x T (hne z hz')).2, ← gift_load (I := I) (P := P) hy' hyR, ← gift_load (I := I) (P := P) hz' hzR]
    exact h.load.gift_disj hP y z hyz
/-- Step 3, the conditions (L1) to (L4) -/
theorem Ready.release_L4 (h : I.Ready P F s l H) (hF : I.Calm P F) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (hk : I.Lazy P v ∨ I.Middle P v) (hr : ∀ r ∈ l.R, I.Reach P s l r v) (x : A) (U : Finset G) (g : G) (T : Finset G)
    (ho : I.Offer P F H v x U g T) (hTr : I.Tried P F s l X) (hX : X x T) (hx : ¬ I.Reach P s l x v) (m w : A)
    (n : ℕ) (hb : I.Before P F s (l.add v x T) v m w n) :
    ∀ r ∈ insert m l.R, I.Leader P ((l.add v x T).x r) → ∀ k ∈ insert v l.L, k ∉ insert m l.R →
      ¬ I.K ((l.add v x T).x r) ⊂ (l.add v x T).T k := by
  have hP : I.Valid P := hF.1.1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.before_facts hF hs v hv hk hr x U g T ho hTr hX hx m w n hb
  have hsub : T ⊆ P v ∪ pile P H := ho.sub.trans (union_subset_union_right ho.pile)
  have hvR : v ∉ l.R := fun h' => hv (h.load.rel h')
  intro r hr' hl k hk' hkR hK
  have hkm : k ≠ m := fun e => hkR (e ▸ mem_insert_self _ _)
  have hkR' : k ∉ l.R := fun h' => hkR (mem_insert_of_mem h')
  rcases mem_insert.1 hr' with rfl | hr'
  · have hc : I.Claim ((l.add v x T).x r) (P ((l.add v x T).x r)) ((l.add v x T).T r) := by
      rcases f3 with rfl | ⟨h5, -⟩
      · rw [(add_new l r x T).1, (add_new l r x T).2]; exact ho.claim
      · have hne : r ≠ v := fun e => hv (e ▸ h5)
        rw [(add_old x T hne).1, (add_old x T hne).2]; exact h.load.claim r h5
    obtain ⟨-, ⟨g', h5, h6⟩, -⟩ := hl.claim _ hc
    exact disjoint_left.1 (h.add_disj hP v hv x T hsub r k f1 hk' f4 hkR' hkm.symm) h6 (hK.1 h5)
  · have hrv : r ≠ v := fun e => hvR (e ▸ hr')
    rw [(add_old x T hrv).1] at hl hK
    rcases mem_insert.1 hk' with e | hk'
    · rw [e, (add_new l v x T).2] at hK
      exact h.spare hF hs v hv hk hr x T hTr hX ho.ne ho.claim hsub ho.clean (fun h1 h2 => hkm (e.trans (f6 h1 h2).symm)) r hr' hl hK
    · rw [(add_old x T fun e : k = v => hv (e ▸ hk')).2] at hK
      exact h.load.noK r hr' hl k hk' hkR' hK
/-- Step 3, the condition (L5) -/
theorem Ready.release_L5 (h : I.Ready P F s l H) (hF : I.Calm P F) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (hk : I.Lazy P v ∨ I.Middle P v) (hr : ∀ r ∈ l.R, I.Reach P s l r v) (x : A) (U : Finset G) (g : G) (T : Finset G)
    (ho : I.Offer P F H v x U g T) (hTr : I.Tried P F s l X) (hX : X x T) (hx : ¬ I.Reach P s l x v) (m w : A)
    (n : ℕ) (hb : I.Before P F s (l.add v x T) v m w n) :
    ∃ v₁, I.L5 P s ((l.add v x T).release m) v₁ := by
  classical
  have hP : I.Valid P := hF.1.1
  have hvf := (hP.two_goods v hk).1
  have hva : ¬ I.Act P l v := fun h' => h'.elim hv hvf
  have hvs : ¬ I.Soft P v := fun h' => by have := (hP.two_goods v hk).2; have := h'.1.2.2; omega
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.before_facts hF hs v hv hk hr x U g T ho hTr hX hx m w n hb
  have hW : ∀ y, I.InW P F y → ¬ I.Soft P y := fun y hy h' => hy.elim (fun h'' => h''.not.2.2.2 h') fun h'' => by
    have := h''.1.2.1; have := h'.1.2.2; omega
  have hnx := add_nx (I := I) (P := P) (s := s) l v x T
  have hmA : I.Act P (l.add v x T) m := .inl f1
  have hmw : nx s (l.add v x T) m = w := by rw [← hb.eq_m, ← Function.iterate_succ_apply' (nx s (l.add v x T))]; exact hb.eq_w
  -- on the walk from `v` to `m`, an agent whose next agent is soft lands on it
  have hland : ∀ i, i < n → I.Soft P ((nx s (l.add v x T))^[i + 1] v) →
      I.Lands P ((l.add v x T).release m) ((nx s (l.add v x T))^[i] v) ((nx s (l.add v x T))^[i + 1] v) := fun i hi hs' => by
    have hA := hb.act i hi.le
    have hfirst := hb.first i
    rw [Function.iterate_succ_apply'] at hs' ⊢
    generalize e0 : (nx s (l.add v x T))^[i] v = y at *
    have hyL : y ∈ (l.add v x T).L := by
      by_contra h'
      have hyf := hA.resolve_left h'
      have hyv : y ≠ v := fun e => hvf (e ▸ hyf)
      rw [nx, if_neg h'] at hs'
      exact hfirst (Nat.one_le_iff_ne_zero.2 fun e => hyv (by rw [← e0, e]; rfl)) hi.le (.inl (hs.leader hP y hyf (.inr hs')))
    have hyx : nx s (l.add v x T) y = (l.add v x T).x y := by rw [nx, if_pos hyL]
    refine ⟨hyL, fun hyR => ?_, hyx.symm, hs'⟩
    rcases mem_insert.1 hyR with e | hyR
    · rw [e, hmw] at hs'; exact hW w hb.inW hs'
    · have hyv : y ≠ v := fun e => hv (e ▸ h.load.rel hyR)
      rw [hyx, (add_old x T hyv).1] at hs'
      exact hW _ (h.load.key y hyR).1 hs'
  -- so there is an agent that is not soft, and from there on each agent lands on the next one
  have hm5 : I.Soft P m → ∃ j, j < n ∧ ¬ I.Soft P ((nx s (l.add v x T))^[j] v) ∧ ∀ i, j ≤ i → i < n →
      I.Lands P ((l.add v x T).release m) ((nx s (l.add v x T))^[i] v) ((nx s (l.add v x T))^[i + 1] v) := fun hms => by
    have hn : 0 < n := Nat.pos_of_ne_zero fun e => hvs (by rw [show v = m by rw [← hb.eq_m, e]; rfl]; exact hms)
    have key : ∀ d, d ≤ n → (∀ i, n - d ≤ i → i < n → I.Lands P ((l.add v x T).release m) ((nx s (l.add v x T))^[i] v) ((nx s (l.add v x T))^[i + 1] v)) →
        I.Soft P ((nx s (l.add v x T))^[n - d] v) → ∃ j, j < n ∧ ¬ I.Soft P ((nx s (l.add v x T))^[j] v) ∧ ∀ i, j ≤ i → i < n →
          I.Lands P ((l.add v x T).release m) ((nx s (l.add v x T))^[i] v) ((nx s (l.add v x T))^[i + 1] v) := by
      intro d hd h1 h2
      induction hk : n - d using Nat.strong_induction_on generalizing d with
      | _ q ih =>
        have hq : n - d ≠ 0 := fun e => hvs (by rw [e] at h2; exact h2)
        have h3 := hland (n - (d + 1)) (by omega) (by rw [show n - (d + 1) + 1 = n - d by omega]; exact h2)
        have h4 : ∀ i, n - (d + 1) ≤ i → i < n → I.Lands P ((l.add v x T).release m) ((nx s (l.add v x T))^[i] v) ((nx s (l.add v x T))^[i + 1] v) := fun i hi hi' => by
          rcases Nat.lt_or_ge i (n - d) with h5 | h5
          · rw [show i = n - (d + 1) by omega]; exact h3
          · exact h1 i h5 hi'
        by_cases h5 : I.Soft P ((nx s (l.add v x T))^[n - (d + 1)] v)
        · exact ih (n - (d + 1)) (by omega) (d + 1) (by omega) h4 h5 rfl
        · exact ⟨_, by omega, h5, h4⟩
    exact key 0 (by omega) (fun i h1 h2 => absurd h2 (by omega)) (by rw [Nat.sub_zero, hb.eq_m]; exact hms)
  -- the condition for `m` if the walk begins at `v₁` and comes to `v` after `a` steps
  have hm : ∀ v₁ a, (∀ i, i < a → I.Act P (l.add v x T) ((nx s (l.add v x T))^[i] v₁)) → (nx s (l.add v x T))^[a] v₁ = v →
      ∃ k, (∀ i, i < k → I.Act P (l.add v x T) ((nx s (l.add v x T))^[i] v₁)) ∧ (nx s (l.add v x T))^[k] v₁ = m ∧
      (I.Soft P m → ∃ j, j < k ∧ ¬ I.Soft P ((nx s (l.add v x T))^[j] v₁) ∧ ∀ i, j ≤ i → i < k →
        I.Lands P ((l.add v x T).release m) ((nx s (l.add v x T))^[i] v₁) ((nx s (l.add v x T))^[i + 1] v₁)) := fun v₁ a h1 h2 => by
    have e : ∀ i, (nx s (l.add v x T))^[i + a] v₁ = (nx s (l.add v x T))^[i] v := fun i => by rw [Function.iterate_add_apply, h2]
    refine ⟨n + a, fun i hi => ?_, by rw [e, hb.eq_m], fun hms => ?_⟩
    · by_cases hia : i < a
      · exact h1 i hia
      · have := hb.act (i - a) (by omega)
        rwa [← e, Nat.sub_add_cancel (by omega)] at this
    · obtain ⟨j, j1, j2, j3⟩ := hm5 hms
      refine ⟨j + a, by omega, by rw [e]; exact j2, fun i h3 h4 => ?_⟩
      have := j3 (i - a) (by omega) (by omega)
      rwa [← e, ← e, show i - a + 1 + a = i + 1 by omega, Nat.sub_add_cancel (by omega)] at this
  rcases l.R.eq_empty_or_nonempty with hR | hR
  · refine ⟨v, hvs, fun r hr' => ?_⟩
    rcases mem_insert.1 hr' with rfl | hr'
    · exact hm v 0 (fun i hi => absurd hi (Nat.not_lt_zero i)) rfl
    · exact absurd (show r ∈ l.R from hr') (by rw [hR]; exact notMem_empty _)
  · obtain ⟨v₁, h1, h2⟩ := h.load.walk hR
    -- the walks of the old loading
    have hold : ∀ y k, (∀ i, i < k → I.Act P l ((nx s l)^[i] y)) → ∀ i, i ≤ k → (nx s (l.add v x T))^[i] y = (nx s l)^[i] y := fun y k hk' i => by
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        exact (hnx.2 _ fun e => hva (e ▸ hk' i (by omega))).1
    refine ⟨v₁, h1, fun r hr' => ?_⟩
    rcases mem_insert.1 hr' with rfl | hr'
    · obtain ⟨r₀, hr₀⟩ := hR
      obtain ⟨k, k1, k2, -⟩ := h2 r₀ hr₀
      obtain ⟨a, a1, a2⟩ := h.reach_add x T hva ((show I.Reach P s l v₁ r₀ from ⟨k, k1, k2⟩).trans (hr r₀ hr₀))
      exact hm v₁ a a1 a2
    · obtain ⟨k, k1, k2, k3⟩ := h2 r hr'
      have e := hold v₁ k k1
      refine ⟨k, fun i hi => ?_, (e k le_rfl).trans k2, fun hrs => ?_⟩
      · change I.Act P (l.add v x T) ((nx s (l.add v x T))^[i] v₁)
        rw [e i hi.le]; exact (hnx.2 _ fun e' => hva (e' ▸ k1 i hi)).2.2 (k1 i hi)
      · obtain ⟨j, j1, j2, j3⟩ := k3 hrs
        refine ⟨j, j1, ?_, fun i i1 i2 => ?_⟩
        · change ¬ I.Soft P ((nx s (l.add v x T))^[j] v₁)
          rw [e j j1.le]; exact j2
        · change I.Lands P ((l.add v x T).release m) ((nx s (l.add v x T))^[i] v₁) ((nx s (l.add v x T))^[i + 1] v₁)
          rw [e i i2.le, e (i + 1) i2]
          obtain ⟨p1, p2, p3, p4⟩ := j3 i i1 i2
          have hpv : (nx s l)^[i] v₁ ≠ v := fun e' => hv (e' ▸ p1)
          have e2 : (l.add v x T).x ((nx s l)^[i] v₁) = (nx s l)^[i + 1] v₁ := (add_old x T hpv).1.trans p3
          refine ⟨mem_insert_of_mem p1, fun h' => ?_, e2, p4⟩
          rcases mem_insert.1 h' with h' | h'
          · rw [h', f2] at e2; exact hW w hb.inW (e2 ▸ p4)
          · exact p2 h'
theorem Ready.release_load (h : I.Ready P F s l H) (hF : I.Calm P F) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (hk : I.Lazy P v ∨ I.Middle P v) (hr : ∀ r ∈ l.R, I.Reach P s l r v) (x : A) (U : Finset G) (g : G) (T : Finset G)
    (ho : I.Offer P F H v x U g T) (hTr : I.Tried P F s l X) (hX : X x T) (hx : ¬ I.Reach P s l x v) (m w : A)
    (n : ℕ) (hb : I.Before P F s (l.add v x T) v m w n) :
    I.Load P F s ((l.add v x T).release m) := by
  classical
  have hP : I.Valid P := hF.1.1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.before_facts hF hs v hv hk hr x U g T ho hTr hX hx m w n hb
  have hJ : pile P H ⊆ J P := fun g hg => ((mem_pile g).1 hg).1
  have hsub : T ⊆ P v ∪ pile P H := ho.sub.trans (union_subset_union_right ho.pile)
  have hne : ∀ y ∈ l.L, y ≠ v := fun y hy e => hv (e ▸ hy)
  have ex : ∀ y ∈ l.L, ((l.add v x T).release m).x y = l.x y := fun y hy => (add_old x T (hne y hy)).1
  have eT : ∀ y ∈ l.L, ((l.add v x T).release m).T y = l.T y := fun y hy => (add_old x T (hne y hy)).2
  have vx : ((l.add v x T).release m).x v = x := (add_new l v x T).1
  have vT : ((l.add v x T).release m).T v = T := (add_new l v x T).2
  have hvc := (hP.two_goods v hk).2
  constructor
  · intro y hy; rcases mem_insert.1 hy with e | hy
    exacts [.inr (e ▸ hk), h.load.kind y hy]
  · exact insert_subset f1 (h.load.rel.trans (subset_insert _ _))
  · intro y hy; rcases mem_insert.1 hy with e | hy
    · rw [e, vx]; exact ho.ne
    · rw [ex y hy]; exact h.load.ne y hy
  · intro y hy; rcases mem_insert.1 hy with e | hy
    · rw [e, vx, vT]; exact ho.claim
    · rw [ex y hy, eT y hy]; exact h.load.claim y hy
  · intro y hy; rcases mem_insert.1 hy with e | hy
    · rw [e, vT]; exact hsub.trans (union_subset_union_right hJ)
    · rw [eT y hy]; exact h.load.sub y hy
  · intro y hy; rcases mem_insert.1 hy with e | hy
    · rw [e, vT]; exact ho.meets
    · rw [eT y hy]; exact h.load.meets y hy
  · intro y hy; rcases mem_insert.1 hy with e | hy
    · rw [e, vT]; exact ho.clean
    · rw [eT y hy]; exact h.load.clean y hy
  · intro y hy z hz hyR hzR hyz
    exact (h.add_disj hP v hv x T hsub y z hy hz (fun h' => hyR (mem_insert_of_mem h')) (fun h' => hzR (mem_insert_of_mem h')) hyz).mono
      inter_subset_left inter_subset_left
  · intro y x' T' hF'
    obtain ⟨h1, h2, h3, h4⟩ := h.load.full y x' T' hF'
    refine ⟨mem_insert_of_mem h1, fun h' => ?_, (ex y h1).trans h3, (eT y h1).trans h4⟩
    rcases mem_insert.1 h' with e | h'
    · rcases f3 with h5 | ⟨-, h5⟩
      · exact hne y h1 (e.trans h5)
      · have := (hP.two_goods y (hF.1.2.kind y x' T' hF')).2; have := h5.2.2; rw [e] at *; omega
    · exact h2 h'
  · intro y hy hyR hmid hFy; rcases mem_insert.1 hy with e | hy
    · subst e
      rw [vT]
      have h1 : (T ∩ P y).card ≤ 1 := by
        by_contra hc
        have h5 := eq_of_subset_of_card_le (inter_subset_right : T ∩ P y ⊆ P y) (by rw [hvc]; omega)
        exact hyR (by rw [← f6 hmid (h5 ▸ inter_subset_left)]; exact mem_insert_self _ _)
      have h2 : 0 < (T ∩ P y).card := card_pos.2 (not_disjoint_iff_nonempty_inter.1 ho.meets)
      omega
    · rw [eT y hy]; exact h.load.half y hy (fun h' => hyR (mem_insert_of_mem h')) hmid hFy
  · intro y hy hsm hso; rcases mem_insert.1 hy with e | hy
    · have := hsm.2.2; rw [e] at this; omega
    · rw [ex y hy] at hso ⊢
      obtain ⟨h1, h2⟩ := h.load.order y hy hsm hso
      exact ⟨mem_insert_of_mem h1, h2⟩
  · intro r hr'; rcases mem_insert.1 hr' with e | hr'
    · rw [e, show ((l.add v x T).release m).x m = w from f2]; exact ⟨hb.inW, f5⟩
    · rw [ex r (h.load.rel hr')]; exact h.load.key r hr'
  · exact h.release_L4 hF hs v hv hk hr x U g T ho hTr hX hx m w n hb
  · exact fun _ => h.release_L5 hF hs v hv hk hr x U g T ho hTr hX hx m w n hb
/-- Step 4 -/
theorem Ready.release_store (h : I.Ready P F s l H) (hF : I.Calm P F) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (hk : I.Lazy P v ∨ I.Middle P v) (hr : ∀ r ∈ l.R, I.Reach P s l r v) (x : A) (U : Finset G) (g : G) (T : Finset G)
    (ho : I.Offer P F H v x U g T) (hTr : I.Tried P F s l X) (hX : X x T) (hx : ¬ I.Reach P s l x v) (m w : A)
    (n : ℕ) (hb : I.Before P F s (l.add v x T) v m w n) :
    I.Store P ((l.add v x T).release m) (give H v m U g) := by
  classical
  have hP : I.Valid P := hF.1.1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h.before_facts hF hs v hv hk hr x U g T ho hTr hX hx m w n hb
  have hJ : pile P H ⊆ J P := fun g hg => ((mem_pile g).1 hg).1
  have hne : ∀ y ∈ l.L, y ≠ v := fun y hy e => hv (e ▸ hy)
  have hgp := ho.pile ho.last
  have eT : ∀ y ∈ l.L, ((l.add v x T).release m).T y = l.T y := fun y hy => (add_old x T (hne y hy)).2
  have vT : ((l.add v x T).release m).T v = T := (add_new l v x T).2
  have gv : give H v m U g v = U.erase g := Function.update_self _ _ _
  have gm : m ≠ v → give H v m U g m = {g} := fun h' => by rw [give, Function.update_of_ne h', Function.update_self]
  have go : ∀ y, y ≠ v → y ≠ m → give H v m U g y = H y := fun y h1 h2 => by rw [give, Function.update_of_ne h1, Function.update_of_ne h2]
  have hvm : v ∉ insert m l.R → m ≠ v := fun h' e => h' (by rw [e]; exact mem_insert_self _ _)
  -- the goods that are stored now are in `U`, or they were stored by the same agent
  have hcase : ∀ y, y ≠ v → give H v m U g y = H y ∨ (y = m ∧ give H v m U g y = {g}) := fun y h1 => by
    by_cases h2 : y = m
    · exact .inr ⟨h2, by rw [h2]; exact gm (h2 ▸ h1)⟩
    · exact .inl (go y h1 h2)
  have hUH : ∀ y, Disjoint U (H y) := fun y => disjoint_left.2 fun g' h1 h2 => ((mem_pile g').1 (ho.pile h1)).2 y h2
  have hgH : ∀ y, g ∉ H y := fun y => ((mem_pile g).1 hgp).2 y
  have hd : ∀ y z, y ≠ v → z ≠ v → y ≠ z → Disjoint (give H v m U g y) (give H v m U g z) := fun y z hy hz hyz => by
    rcases hcase y hy with e | ⟨e1, e⟩ <;> rcases hcase z hz with e' | ⟨e1', e'⟩ <;> rw [e, e']
    · exact h.store.disj y z hyz
    · exact disjoint_singleton_right.2 (hgH y)
    · exact disjoint_singleton_left.2 (hgH z)
    · exact absurd (e1.trans e1'.symm) hyz
  have hdv : ∀ z, z ≠ v → Disjoint (U.erase g) (give H v m U g z) := fun z hz => by
    rcases hcase z hz with e | ⟨-, e⟩ <;> rw [e]
    · exact (hUH z).mono_left (erase_subset _ _)
    · exact disjoint_singleton_right.2 (notMem_erase _ _)
  refine ⟨fun y => ?_, fun y z hyz => ?_, fun y hy => ?_, fun y => ?_, fun y hy hyR => ?_, fun y hy hyR hsm => ?_⟩
  · by_cases hyv : y = v
    · rw [hyv, gv]; exact (erase_subset _ _).trans (ho.pile.trans hJ)
    · rcases hcase y hyv with e | ⟨-, e⟩ <;> rw [e]
      exacts [h.store.sub y, singleton_subset_iff.2 (hJ hgp)]
  · by_cases hyv : y = v
    · rw [hyv, gv]; exact hdv z fun e => hyz (hyv.trans e.symm)
    · by_cases hzv : z = v
      · rw [hzv, gv]; exact (hdv y hyv).symm
      · exact hd y z hyv hzv hyz
  · rw [go y (fun e => hy (by rw [e]; exact mem_insert_self _ _)) fun e => hy (e ▸ f1)]
    exact h.store.only y fun h' => hy (mem_insert_of_mem h')
  · by_cases hyv : y = v
    · rw [hyv, gv]; exact ho.before
    · rcases hcase y hyv with e | ⟨e1, e⟩ <;> rw [e]
      · exact h.store.clean y
      · obtain ⟨-, h5⟩ := f3.resolve_left (e1 ▸ hyv)
        rw [e1]
        refine fun j T' _ hT' => hP.pair_clean m h5.1 _ (union_subset_union_right (singleton_subset_iff.2 (hJ hgp))) ?_ j T' hT'
        exact (card_union_le _ _).trans (by have := h5.2.2; rw [card_singleton]; omega)
  · refine disjoint_left.2 fun g' h1 h2 => ?_
    rw [mem_pile] at h2
    rcases mem_insert.1 hy with e | hy
    · rw [e, vT] at h1
      have hmv := hvm (e ▸ hyR)
      rcases mem_union.1 (ho.sub h1) with h3 | h3
      · exact (mem_J g').1 h2.1 v h3
      · by_cases hg' : g' = g
        · exact h2.2 m (by rw [gm hmv, hg']; exact mem_singleton_self _)
        · exact h2.2 v (by rw [gv]; exact mem_erase.2 ⟨hg', h3⟩)
    · rw [eT y hy] at h1
      have hyR' : y ∉ l.R := fun h' => hyR (mem_insert_of_mem h')
      by_cases hp : g' ∈ pile P H
      · exact disjoint_left.1 (h.store.cost y hy hyR') h1 hp
      · -- `m` puts `g'` back on the pile
        obtain ⟨z, hz⟩ : ∃ z, g' ∈ H z := by
          by_contra hc; push Not at hc
          exact hp ((mem_pile g').2 ⟨h2.1, hc⟩)
        have hzv : z ≠ v := fun e => by rw [e, h.store.only v hv] at hz; simp at hz
        have hzm : z = m := by
          by_contra hzm; exact h2.2 z (by rw [go z hzv hzm]; exact hz)
        obtain ⟨h5, h6⟩ := f3.resolve_left (hzm ▸ hzv)
        rw [hzm, h.store.small m h5 f4 h6] at hz
        exact disjoint_left.1 (h.load.cost y hy m h5 hyR' f4 fun e => hyR (by rw [e]; exact mem_insert_self _ _)) (mem_inter.2 ⟨h1, h2.1⟩) hz
  · have hyv : y ≠ v := fun e => by have := (hP.two_goods v hk).2; have := hsm.2.2; rw [e] at *; omega
    have hy' : y ∈ l.L := (mem_insert.1 hy).resolve_left hyv
    rw [go y hyv fun e => hyR (by rw [e]; exact mem_insert_self _ _), eT y hy']
    exact h.store.small y hy' (fun h' => hyR (mem_insert_of_mem h')) hsm
/-- **Proposition 7.4** -/
theorem Ready.step (h : I.Ready P F s l H) (hF : I.Calm P F) (hTr : I.Tried P F s l X) (hs : I.Points P s) (v : A) (hv : v ∉ l.L)
    (hk : I.Lazy P v ∨ I.Middle P v) (hr : ∀ r ∈ l.R, I.Reach P s l r v) (x : A) (U : Finset G) (g : G) (T : Finset G)
    (ho : I.Offer P F H v x U g T) (hX : X x T) :
    ∃ m w n v', I.Before P F s (l.add v x T) v m w n ∧ I.Reach P s (l.add v x T) v v' ∧
      I.Ready P F s ((l.add v x T).release m) (give H v m U g) ∧ v' ∉ insert v l.L ∧ (I.Lazy P v' ∨ I.Middle P v') ∧
      ∀ r ∈ insert m l.R, I.Reach P s ((l.add v x T).release m) r v' := by
  have hP : I.Valid P := hF.1.1
  have hva : ¬ I.Act P l v := fun h' => h'.elim hv (hP.two_goods v hk).1
  have hx := h.not_reach hF hs v hv hk hr x U g T ho hTr hX
  obtain ⟨m, w, n, hb⟩ := h.before hF hs v hv hk x U g T ho hx
  obtain ⟨v', h1, h2, h3⟩ := h.add_end hF hs v hv hk x U g T ho hx
  refine ⟨m, w, n, v', hb, h3, ⟨⟨h.release_load hF hs v hv hk hr x U g T ho hTr hX hx m w n hb,
    h.release_store hF hs v hv hk hr x U g T ho hTr hX hx m w n hb, h.add_acyc hF v x T hv hk hx⟩, fun y hy => mem_insert_of_mem (h.small y hy)⟩,
    h1, h2, fun r hr' => ?_⟩
  change I.Reach P s (l.add v x T) r v'
  have hv' : ¬ I.Act P (l.add v x T) v' := fun h' => h'.elim h1 (hP.two_goods v' h2).1
  rcases mem_insert.1 hr' with e | hr'
  · rw [e]; exact h3.end hv' ⟨n, fun i hi => hb.act i hi.le, hb.eq_m⟩
  · exact (h.reach_add x T hva (hr r hr')).trans h3

end Core
end EFX.K4
