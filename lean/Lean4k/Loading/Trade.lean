import Lean4k.Loading.Defs
import Lean4k.Trades.Ring
/-! # Section 6: Lemma 6.3 (walks are trades) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

variable {I} {P : State A G} {F : Sys A G} {s : A → A} {l : Ld A G}
/-- a trade along a part of a walk: the agents are `y` and the next `n` agents of the walk, and the last one gives `S₀` to `y` -/
structure Along (I : Core A G) (P : State A G) (s : A → A) (l : Ld A G) (y : A) (n : ℕ) (S₀ : Finset G) (σ : Equiv.Perm A) (P' : State A G) : Prop where
  trade : I.Trade P σ (Function.update (I.gift P l) ((nx s l)^[n] y) S₀) P'
  pos : 1 ≤ n
  inj : ∀ i j, i ≤ n → j ≤ n → (nx s l)^[i] y = (nx s l)^[j] y → i = j
  mem : ∀ x, σ x ≠ x ↔ ∃ i, i ≤ n ∧ x = (nx s l)^[i] y
  step : ∀ i, i < n → σ ((nx s l)^[i] y) = (nx s l)^[i + 1] y
  back : σ ((nx s l)^[n] y) = y
  new : P' = I.newState P σ (Function.update (I.gift P l) ((nx s l)^[n] y) S₀)
/-- no trade along a walk of the loading `l` is an improvement. `X x T` says that `T` is the offer to `x` for which Row 7 is tried. -/
structure Tried (I : Core A G) (P : State A G) (F : Sys A G) (s : A → A) (l : Ld A G) (X : A → Finset G → Prop) : Prop where
  still : ∀ {y n S₀ σ P'}, I.Along P s l y n S₀ σ P' → I.Still P P' σ
  lead : ∀ {y n S₀ σ P'}, I.Along P s l y n S₀ σ P' → I.FullSys P' F → I.nL P ≤ I.nL P'
  spare : ∀ {y n S₀ σ P'}, I.Along P s l y n S₀ σ P' → ∀ x T, X x T → F y = none → ¬ I.FullSys P' (Function.update F y (some (x, T)))
theorem Tried.mono {X X' : A → Finset G → Prop} (h : I.Tried P F s l X) (hX : ∀ x T, X' x T → X x T) : I.Tried P F s l X' :=
  ⟨h.still, h.lead, fun h1 x T h2 => h.spare h1 x T (hX x T h2)⟩
/-- a leader has a claim in the holding of `u` and the leftover goods: then no holding strictly contains `K` -/
theorem Valid.fall_clean (hP : I.Valid P) {w u : A} (hw : I.Leader P w) {T : Finset G} (hT : I.Claim w (P w) T) (hu : (P u).card ≤ 2)
    (hs : T ⊆ P u ∪ J P) (j : A) : ¬ I.K w ⊂ P j := fun hK => by
  obtain ⟨-, ⟨g, hg, hg'⟩, -⟩ := hw.claim T hT
  have h1 := card_lt_card hK
  rw [I.card_K] at h1
  rcases mem_union.1 (hs hg') with h2 | h2
  · obtain rfl := hP.toIsState.uniq h2 (hK.1 hg); omega
  · exact (mem_J g).1 h2 j (hK.1 hg)
theorem Load.card_le (h : I.Load P F s l) (hP : I.Valid P) (m : A) (hm : m ∈ l.L) : (P m).card ≤ 2 := by
  rcases h.kind m hm with h' | h' | h'
  exacts [h'.2.2.trans (by omega), (hP.two_goods m (.inl h')).2.le, (hP.two_goods m (.inr h')).2.le]
/-- (T1) for the gift of a frozen agent -/
theorem Load.gift_T1 (h : I.Load P F s l) (hP : I.Valid P) (hs : I.Points P s) (y : A) (hf : I.Frozen P y) :
    I.gift P l y = P y ∧ I.Claim (nx s l y) (P (nx s l y)) (P y) ∧
      ((∃ i, I.Low P i ∧ P y = {I.a i}) → I.Low P (nx s l y) ∧ P y = {I.a (nx s l y)}) := by
  have hl : y ∉ l.L := fun hl => h.not_frozen hP y hl hf
  rw [gift_frozen hl fun hr => hl (h.rel hr), nx, if_neg hl]
  exact ⟨rfl, hs y hf⟩
theorem Load.gift_J (h : I.Load P F s l) (y : A) : I.gift P l y ⊆ P y ∪ J P := (h.gift_sub y).1.trans (union_subset_union_right inter_subset_right)
/-- (T2) for the gifts. The next agent gives `S`. -/
theorem Load.gift_T2 (h : I.Load P F s l) (hP : I.Valid P) (hs : I.Points P s) (y : A) (hy : I.Act P l y) (S : Finset G)
    (hS : I.Middle P (nx s l y) → F (nx s l y) = none → (S ∩ P (nx s l y)).card ≤ 1) :
    ∃ B, I.Receives P y (nx s l y) (I.gift P l y) S B := by
  by_cases hr : y ∈ l.R
  · have hl := h.rel hr
    have hT := h.claim y hl
    have hx : nx s l y = l.x y := by rw [nx, if_pos hl]
    rw [gift_rel hr, ← hx]
    rw [← hx] at hT
    have hk := h.key y hr
    rw [← hx] at hk
    rcases hk.1 with hw | ⟨hw, hF⟩
    · exact ⟨_, .inr (.inr ⟨hw, .inl (by rw [hw.key]), rfl⟩)⟩
    · obtain ⟨p, hp, hp'⟩ : ∃ p ∈ P (nx s l y), p ∉ S := by
        by_contra hc
        have h1 := hS hw hF
        rw [inter_eq_right.2 fun p hp => by by_contra h'; exact hc ⟨p, hp, h'⟩, hw.2.1] at h1; omega
      exact ⟨_, .inr (.inl ⟨hw, rfl, by rw [← (hw.claim _).1 hT]; exact h.sub y hl, p, hp, hp', rfl⟩)⟩
  · by_cases hl : y ∈ l.L
    · rw [gift_load hl hr, nx, if_pos hl]; exact ⟨_, .inl ⟨h.claim y hl, rfl⟩⟩
    · obtain ⟨h1, h2, -⟩ := h.gift_T1 hP hs y (hy.resolve_left hl)
      exact ⟨_, .inl ⟨by rw [h1]; exact h2, rfl⟩⟩
/-- an agent that points gives at most one good of its holding if it is a middle agent in `W` -/
theorem Load.gift_half (h : I.Load P F s l) (hP : I.Valid P) (y : A) (hy : I.Act P l y) (hm : I.Middle P y) (hF : F y = none) :
    (I.gift P l y ∩ P y).card ≤ 1 := by
  by_cases hr : y ∈ l.R
  · rw [gift_rel hr]; exact (card_le_card inter_subset_left).trans (by simp)
  · have hl : y ∈ l.L := hy.resolve_right (hP.two_goods y (.inr hm)).1
    rw [gift_load hl hr]; exact (h.half y hl hr hm hF).le
/-- (T3) for the gifts -/
theorem Load.gift_T3 (h : I.Load P F s l) (y : A) (hy : I.Act P l y) (h3 : (I.gift P l y).card = 3) : I.Clean P y (I.gift P l y) := by
  by_cases hr : y ∈ l.R
  · rw [gift_rel hr] at h3; simp at h3
  · by_cases hl : y ∈ l.L
    · rw [gift_load hl hr]; exact h.clean y hl
    · obtain ⟨g, hg, -⟩ := hy.resolve_left hl
      rw [gift_frozen hl hr, hg] at h3; simp at h3
/-- only a released agent gives `{b}` to a leader -/
theorem Load.gift_rel_of (h : I.Load P F s l) (hP : I.Valid P) (hs : I.Points P s) (y : A) (hy : I.Act P l y) (hw : I.Leader P (nx s l y))
    (hb : I.gift P l y = {I.b (nx s l y)} ∨ I.gift P l y = I.K (nx s l y)) : y ∈ l.R := by
  by_contra hr
  have hT : I.Claim (nx s l y) (P (nx s l y)) (I.gift P l y) := by
    by_cases hl : y ∈ l.L
    · rw [gift_load hl hr, nx, if_pos hl]; exact h.claim y hl
    · obtain ⟨h1, h2, -⟩ := h.gift_T1 hP hs y (hy.resolve_left hl)
      rw [h1]; exact h2
  rcases hb with hb | hb <;> rw [hb] at hT
  · exact hP.no_want _ (.inl hw) _ hT
  · exact (I.mem_tab _).1.2.1 (hw.claim _ hT).1
/-- (T4) for the gifts -/
theorem Load.gift_T4 (h : I.Load P F s l) (hP : I.Valid P) (hs : I.Points P s) (y : A) (hy : I.Act P l y) (hw : I.Leader P (nx s l y))
    (hb : I.gift P l y = {I.b (nx s l y)}) : (∀ z, ¬ I.K (nx s l y) ⊂ I.gift P l z) ∧ ∀ j, ¬ I.K (nx s l y) ⊂ P j := by
  have hr := h.gift_rel_of hP hs y hy hw (.inl hb)
  have hl := h.rel hr
  have hx : nx s l y = l.x y := by rw [nx, if_pos hl]
  rw [hx] at hw ⊢
  have h2 := hP.fall_clean hw (h.claim y hl) (h.card_le hP y hl) (h.sub y hl)
  refine ⟨fun z hK => ?_, h2⟩
  by_cases hz : z ∈ l.R
  · have := card_lt_card hK; rw [gift_rel hz, I.card_K] at this; simp at this
  · by_cases hz' : z ∈ l.L
    · rw [gift_load hz' hz] at hK; exact h.noK y hr hw z hz' hz hK
    · rw [gift_frozen hz' hz] at hK; exact h2 z hK

/-- Lemma 6.3(a): the gifts of agents whose pointers form a ring make it a trade -/
theorem Load.ring_trade (h : I.Load P F s l) (hP : I.Valid P) (hs : I.Points P s) (y : A) (n : ℕ)
    (ha : ∀ i, I.Act P l ((nx s l)^[i] y)) (hc : (nx s l)^[n + 1] y = y)
    (hi : ∀ i j, i ≤ n → j ≤ n → (nx s l)^[i] y = (nx s l)^[j] y → i = j) :
    ∃ σ P', I.Along P s l y n (I.gift P l ((nx s l)^[n] y)) σ P' ∧ I.Trade P σ (I.gift P l) P' ∧ (∀ z, σ z ≠ z ↔ ∃ i, i ≤ n ∧ z = (nx s l)^[i] y) ∧ ∀ z, σ z ≠ z → σ z = nx s l z := by
  have hn : 1 ≤ n := by
    by_contra hn
    obtain rfl : n = 0 := by omega
    exact (h.next_kind hP hs y (ha 0)).1 hc
  obtain ⟨σ, ht, h1, h2⟩ := I.trade_exists P n hn (fun i => (nx s l)^[i] y) hi (I.gift P l) (fun i => (nx s l)^[i + 1] y)
    (fun i => by
      split_ifs with h
      · rw [h, hc]; rfl
      · rfl)
    (fun i _ hf => by rw [Function.iterate_succ_apply']; exact h.gift_T1 hP hs _ hf)
    (fun i _ _ => h.gift_J _)
    (fun i j h1 h2 hij => h.gift_disj hP _ _ fun e => hij (hi i j h1 h2 e))
    (fun i _ => by
      have h1 := ha (i + 1)
      rw [Function.iterate_succ_apply'] at h1 ⊢
      exact h.gift_T2 hP hs _ (ha i) _ (h.gift_half hP _ h1))
    (fun i _ h3 => h.gift_T3 _ (ha i) h3)
    (fun i _ hw hb => by
      rw [Function.iterate_succ_apply'] at hw hb ⊢
      have := h.gift_T4 hP hs _ (ha i) hw hb
      exact ⟨fun j _ => this.1 _, this.2⟩)
  have h3 : ∀ i, i ≤ n → σ ((nx s l)^[i] y) = (nx s l)^[i + 1] y := h1
  refine ⟨σ, _, ⟨?_, hn, hi, h2, fun i hi => h3 i hi.le, (h3 n le_rfl).trans hc, ?_⟩, ht, h2, fun z hz => ?_⟩
  · rw [Function.update_eq_self]; exact ht
  · rw [Function.update_eq_self]
  obtain ⟨i, hi, rfl⟩ := (h2 z).1 hz
  rw [h1 i hi, Function.iterate_succ_apply']

/-- Lemma 6.3(b): the last agent `z` of a part of a walk from `y` gives the set `S₀` to `y` -/
theorem Load.walk_trade (h : I.Load P F s l) (hP : I.Valid P) (hs : I.Points P s) (y z : A) (n : ℕ) (hn : 1 ≤ n) (hz : (nx s l)^[n] y = z)
    (ha : ∀ i, i < n → I.Act P l ((nx s l)^[i] y)) (hi : ∀ i j, i ≤ n → j ≤ n → (nx s l)^[i] y = (nx s l)^[j] y → i = j)
    (hf : ¬ I.Frozen P z) (S₀ : Finset G) (hS : S₀ ⊆ P z ∪ J P) (hr : ∃ B, I.Receives P z y S₀ (I.gift P l y) B)
    (hd : ∀ i, i < n → Disjoint S₀ (I.gift P l ((nx s l)^[i] y))) (h3 : S₀.card = 3 → I.Clean P z S₀)
    (hb : I.Leader P y → S₀ = {I.b y} → ∃ u T, (P u).card ≤ 2 ∧ T ⊆ P u ∪ J P ∧ I.Claim y (P y) T ∧
      ∀ i, i < n → Disjoint T (I.gift P l ((nx s l)^[i] y)))
    (hk : ∀ i, i < n → I.Leader P ((nx s l)^[i + 1] y) → I.gift P l ((nx s l)^[i] y) = {I.b ((nx s l)^[i + 1] y)} →
      ¬ I.K ((nx s l)^[i + 1] y) ⊂ S₀)
    (hw : I.Middle P z → F z = none → (S₀ ∩ P z).card ≤ 1) :
    ∃ σ P', I.Along P s l y n S₀ σ P' ∧ I.Trade P σ (Function.update (I.gift P l) z S₀) P' ∧ (∀ x, σ x ≠ x ↔ ∃ i, i ≤ n ∧ x = (nx s l)^[i] y) ∧
      (∀ i, i < n → σ ((nx s l)^[i] y) = (nx s l)^[i + 1] y) ∧ σ z = y := by
  classical
  have hne : ∀ i, i < n → (nx s l)^[i] y ≠ z := fun i hin e => by have := hi i n hin.le le_rfl (e.trans hz.symm); omega
  have hS' : ∀ i, i < n → Function.update (I.gift P l) z S₀ ((nx s l)^[i] y) = I.gift P l ((nx s l)^[i] y) := fun i hin =>
    Function.update_of_ne (hne i hin) _ _
  have hSz : Function.update (I.gift P l) z S₀ ((nx s l)^[n] y) = S₀ := by rw [hz]; exact Function.update_self _ _ _
  have hS0 : Function.update (I.gift P l) z S₀ y = I.gift P l y := hS' 0 (by omega)
  obtain ⟨σ, ht, h1, h2⟩ := I.trade_exists P n hn (fun i => (nx s l)^[i] y) hi (Function.update (I.gift P l) z S₀)
    (fun i => if i = n then y else (nx s l)^[i + 1] y) (fun i => rfl)
    (fun i hin hf' => by
      have hin : i < n := lt_of_le_of_ne hin fun e => hf (by rw [e, hz] at hf'; exact hf')
      simp only [if_neg hin.ne]
      rw [hS' i hin, Function.iterate_succ_apply']; exact h.gift_T1 hP hs _ hf')
    (fun i hin _ => by
      rcases hin.lt_or_eq with hin | rfl
      · simp only [hS' i hin]; exact h.gift_J _
      · simp only [hSz]; rw [hz]; exact hS)
    (fun i j h1 h2 hij => by
      rcases h1.lt_or_eq with h1 | rfl <;> rcases h2.lt_or_eq with h2 | rfl
      · simp only [hS' i h1, hS' j h2]; exact h.gift_disj hP _ _ fun e => hij (hi i j h1.le h2.le e)
      · simp only [hS' i h1, hSz]; exact (hd i h1).symm
      · simp only [hS' j h2, hSz]; exact hd j h2
      · exact absurd rfl hij)
    (fun i hin => by
      rcases hin.lt_or_eq with hin | rfl
      · simp only [if_neg hin.ne, hS' i hin]
        have h3 : I.Middle P ((nx s l)^[i + 1] y) → F ((nx s l)^[i + 1] y) = none →
            (Function.update (I.gift P l) z S₀ ((nx s l)^[i + 1] y) ∩ P ((nx s l)^[i + 1] y)).card ≤ 1 := by
          rcases (Nat.succ_le_of_lt hin).lt_or_eq with h4 | h4
          · rw [hS' _ h4]; exact h.gift_half hP _ (ha _ h4)
          · rw [show i + 1 = n from h4, hSz, hz]; exact hw
        rw [Function.iterate_succ_apply'] at h3 ⊢
        exact h.gift_T2 hP hs _ (ha i hin) _ h3
      · simp only [if_true, hSz, hS0]; rw [hz]; exact hr)
    (fun i hin h4 => by
      rcases hin.lt_or_eq with hin | rfl
      · simp only [hS' i hin] at h4 ⊢; exact h.gift_T3 _ (ha i hin) h4
      · simp only [hSz] at h4 ⊢; rw [hz]; exact h3 h4)
    (fun i hin hl hb' => by
      rcases hin.lt_or_eq with hin | rfl
      · simp only [if_neg hin.ne, hS' i hin] at hl hb' ⊢
        have h4 := hk i hin hl hb'
        rw [Function.iterate_succ_apply'] at hl hb' h4 ⊢
        have h5 := h.gift_T4 hP hs _ (ha i hin) hl hb'
        refine ⟨fun j hj => ?_, h5.2⟩
        rcases hj.lt_or_eq with hj | rfl
        · rw [hS' j hj]; exact h5.1 _
        · rw [hSz]; exact h4
      · simp only [if_true, hSz] at hl hb' ⊢
        obtain ⟨u, T, h4, h5, h6, h7⟩ := hb hl hb'
        refine ⟨fun j hj hK => ?_, hP.fall_clean hl h6 h4 h5⟩
        rcases hj.lt_or_eq with hj | rfl
        · rw [hS' j hj] at hK
          obtain ⟨-, ⟨g, hg, hg'⟩, -⟩ := hl.claim T h6
          exact disjoint_left.1 (h7 j hj) hg' (hK.1 hg)
        · rw [hSz, hb'] at hK
          have := card_lt_card hK; rw [I.card_K] at this; simp at this)
  have h3 : σ z = y := by
    have := h1 n le_rfl
    rw [if_pos rfl] at this; simpa only [hz] using this
  have h4 : ∀ i, i < n → σ ((nx s l)^[i] y) = (nx s l)^[i + 1] y := fun i hin => by rw [h1 i hin.le, if_neg hin.ne]
  exact ⟨σ, _, ⟨by rw [hz]; exact ht, hn, hi, h2, h4, by rw [hz]; exact h3, by rw [hz]⟩, ht, h2, h4, h3⟩

/-- a state for which Table 1 has no improvement -/
theorem Final.tried (h : I.Final P F) (X : A → Finset G → Prop) : I.Tried P F s l X :=
  ⟨fun hA => ⟨h.no_raise hA.trade, by obtain ⟨S'', h'⟩ := hA.trade.whole h.calm.noGain (h.no_raise hA.trade); exact h.no_raise h'⟩, fun hA hF => h.no_lead hA.trade hF,
    fun hA x T _ hF => h.no_spare hA.trade _ x T hF⟩

end Core
end EFX.K4
