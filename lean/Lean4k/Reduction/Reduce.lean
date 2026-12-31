import Lean4k.Reduction.Core
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
/-!
# Section 3: Lemma 3.1 (reduction)

An agent that is not balanced takes at most one good and leaves (`reduce_step`, `exists_step`). If one agent is left, it takes everything. If all
agents are balanced, goods that are worth nothing are added, and the values are changed so that every agent has four relevant goods and different sets
of them have different values (`core_of_balanced`): the new value is `N * v i g + 2 ^ (number of g)` for four goods that contain the relevant goods of
`i`, and `0` otherwise, with a power `N` of 2 that is larger than all sums of the small terms. Strict inequalities between old sums stay.
-/
set_option autoImplicit false
open Finset
namespace EFX.K4

/-- the agent `i` is **balanced**: it has a relevant good, and each of its relevant goods is worth less than all other goods together -/
def Balanced {A G : Type} [Fintype G] [DecidableEq G] (v : A → G → ℕ) (i : A) : Prop :=
  (∃ g, 0 < v i g) ∧ ∀ g, 0 < v i g → v i g < ∑ h ∈ univ.erase g, v i h

/-- at most four goods have positive value -/
def AtMost4 {A G : Type} [Fintype G] (v : A → G → ℕ) : Prop := ∀ i, (univ.filter fun g => 0 < v i g).card ≤ 4

/-- one step of the reduction: agent `i₀` takes `M` (at most one good) and values the rest at most as much -/
theorem reduce_step {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (v : A → G → ℕ) (i₀ : A) (M : Finset G)
    (hM : M.card ≤ 1) (hv : ∑ g ∈ univ \ M, v i₀ g ≤ ∑ g ∈ M, v i₀ g)
    (X' : {g // g ∉ M} → {j // j ≠ i₀}) (hX' : EFX0G (fun (i : {j // j ≠ i₀}) (g : {g // g ∉ M}) => v i g) X') :
    ∃ X : G → A, EFX0G v X ∧ ∀ g (h : g ∉ M), X g = X' ⟨g, h⟩ := by
  let X : G → A := fun g => if h : g ∈ M then i₀ else X' ⟨g, h⟩
  have hX1 : ∀ g ∈ M, X g = i₀ := fun g h => dif_pos h
  have hX2 : ∀ g (h : g ∉ M), X g = X' ⟨g, h⟩ := fun g h => dif_neg h
  have hX0 : ∀ g, X g = i₀ ↔ g ∈ M := by
    intro g
    by_cases h : g ∈ M
    · simp [h, hX1 g h]
    · rw [hX2 g h]; simp [h, (X' ⟨g, h⟩).2]
  have hf0 : (univ.filter fun g => X g = i₀) = M := by ext g; simp [hX0]
  have hfj : ∀ j : {j // j ≠ i₀}, (univ.filter fun g => X g = j) = (univ.filter fun g => X' g = j).map (Function.Embedding.subtype _) := by
    intro j; ext g
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · intro h
      have hg : g ∉ M := fun hg => j.2 (h.symm.trans (hX1 g hg))
      exact ⟨hg, Subtype.ext ((hX2 g hg).symm.trans h)⟩
    · rintro ⟨hg, h⟩; rw [hX2 g hg, h]
  refine ⟨X, fun i j hij h hh => ?_, hX2⟩
  by_cases hi : i = i₀
  · subst hi
    rw [hf0]
    refine le_trans (sum_le_sum_of_subset fun g hg => ?_) hv
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hg
    exact mem_sdiff.2 ⟨mem_univ _, fun hgM => hij ((hX1 g hgM).symm.trans hg.2)⟩
  · by_cases hj : j = i₀
    · subst hj
      have : (univ.filter fun g => X g = j).erase h = ∅ := by
        rw [← card_eq_zero, card_erase_of_mem (by simp [hh]), hf0]; omega
      rw [this]; simp
    · have hhM : h ∉ M := fun h' => hj (hh.symm.trans (hX1 h h'))
      have := hX' ⟨i, hi⟩ ⟨j, hj⟩ (fun e => hij (congrArg Subtype.val e)) ⟨h, hhM⟩ (Subtype.ext ((hX2 h hhM).symm.trans hh))
      rw [hfj ⟨i, hi⟩, hfj ⟨j, hj⟩, sum_map]
      have he : ((univ.filter fun g => X' g = ⟨j, hj⟩).map (Function.Embedding.subtype _)).erase h =
          ((univ.filter fun g => X' g = ⟨j, hj⟩).erase ⟨h, hhM⟩).map (Function.Embedding.subtype _) := by
        rw [map_erase]; rfl
      rw [he, sum_map]
      exact this

/-- an agent that is not balanced can be served and deleted -/
theorem exists_step {A G : Type} [Fintype G] [DecidableEq G] (v : A → G → ℕ) (i : A) (hc : ¬ Balanced v i) :
    ∃ M : Finset G, M.card ≤ 1 ∧ ∑ g ∈ univ \ M, v i g ≤ ∑ g ∈ M, v i g := by
  by_cases h : ∃ g, 0 < v i g
  · have hc' : ¬ ∀ g, 0 < v i g → v i g < ∑ h ∈ univ.erase g, v i h := fun h' => hc ⟨h, h'⟩
    push Not at hc'
    obtain ⟨g, _, hg⟩ := hc'
    refine ⟨{g}, by simp, ?_⟩
    rw [sum_singleton, sdiff_singleton_eq_erase]; exact hg
  · push Not at h
    refine ⟨∅, by simp, ?_⟩
    rw [sum_eq_zero fun g _ => Nat.le_zero.1 (h g)]; exact Nat.zero_le _

/-- four goods with different values, in decreasing order -/
theorem exists_names {G : Type} [DecidableEq G] (w : G → ℕ) (R : Finset G) (hinj : ∀ x ∈ R, ∀ y ∈ R, w x = w y → x = y) (h4 : R.card = 4) :
    ∃ a b c d, R = {a, b, c, d} ∧ w b < w a ∧ w c < w b ∧ w d < w c := by
  have pick : ∀ R : Finset G, (∀ x ∈ R, ∀ y ∈ R, w x = w y → x = y) → R.Nonempty → ∃ a ∈ R, ∀ x ∈ R.erase a, w x < w a := fun R hR hne => by
    obtain ⟨a, ha, hmax⟩ := exists_max_image R w hne
    refine ⟨a, ha, fun x hx => lt_of_le_of_ne (hmax x (mem_erase.1 hx).2) fun e => (mem_erase.1 hx).1 (hR x (mem_erase.1 hx).2 a ha e)⟩
  have sub : ∀ (R : Finset G) a, (∀ x ∈ R, ∀ y ∈ R, w x = w y → x = y) → ∀ x ∈ R.erase a, ∀ y ∈ R.erase a, w x = w y → x = y :=
    fun R a h x hx y hy => h x (mem_erase.1 hx).2 y (mem_erase.1 hy).2
  obtain ⟨a, ha, h1⟩ := pick R hinj (card_pos.1 (by omega))
  have k1 := card_erase_of_mem ha
  obtain ⟨b, hb, h2⟩ := pick _ (sub R a hinj) (card_pos.1 (by omega))
  have k2 := card_erase_of_mem hb
  obtain ⟨c, hc, h3⟩ := pick _ (sub _ b (sub R a hinj)) (card_pos.1 (by omega))
  have k3 := card_erase_of_mem hc
  obtain ⟨d, hd⟩ := card_eq_one.1 (by omega : (((R.erase a).erase b).erase c).card = 1)
  refine ⟨a, b, c, d, ?_, h1 b hb, h2 c hc, h3 d (by rw [hd]; exact mem_singleton_self d)⟩
  rw [← hd, insert_erase hc, insert_erase hb, insert_erase ha]

/-- **the values after the reduction** (the second part of the proof of Lemma 3.1). Four goods `none, …` that are worth nothing to anybody are
added, so the goods are `G ⊕ Fin 4`. Strict inequalities between old sums stay, and an EFX₀ allocation for the new values gives one for the old
values on the old goods. -/
theorem core_of_balanced (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (v : A → G → ℕ)
    (h4 : AtMost4 v) (hc : ∀ i, Balanced v i) : ∃ I : Core A (G ⊕ Fin 4),
      (∀ i (S T : Finset (G ⊕ Fin 4)), ∑ g ∈ S, Sum.elim (v i) 0 g < ∑ g ∈ T, Sum.elim (v i) 0 g → ∑ g ∈ S, I.v i g < ∑ g ∈ T, I.v i g) ∧
      ∀ X : G ⊕ Fin 4 → A, EFX0G I.v X → EFX0G v (X ∘ Sum.inl) := by
  classical
  let G' := G ⊕ Fin 4
  let w : A → G' → ℕ := fun i => Sum.elim (v i) 0
  let ix : G' → ℕ := fun g => Fintype.equivFin G' g
  have hix : Function.Injective ix := fun g g' e => (Fintype.equivFin G').injective (Fin.ext e)
  let N := 2 ^ Fintype.card G'
  -- the small terms
  let t : Finset G' → ℕ := fun S => ∑ g ∈ S, 2 ^ ix g
  have ht : ∀ S, t S = ∑ k ∈ S.image ix, 2 ^ k := fun S => (sum_image fun x _ y _ e => hix e).symm
  have htN : ∀ S, t S < N := fun S => by
    rw [ht]
    refine Nat.geomSum_lt le_rfl fun k hk => ?_
    obtain ⟨g, -, rfl⟩ := mem_image.1 hk
    exact (Fintype.equivFin G' g).2
  have htinj : ∀ S T, t S = t T → S = T := fun S T e => by
    rw [ht, ht] at e
    exact image_injective hix (geomSum_injective le_rfl e)
  -- four goods that contain the relevant goods
  have hR : ∀ i, ∃ R : Finset G', (univ.filter fun g => 0 < w i g) ⊆ R ∧ R.card = 4 := fun i => by
    refine exists_superset_card_eq ?_ (by simp [G'])
    refine le_trans ((card_le_card (t := (univ.filter fun g => 0 < v i g).image (Sum.inl : G → G')) fun g hg => ?_).trans card_image_le) (h4 i)
    rcases g with g | g
    · exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ g, (mem_filter.1 hg).2⟩)
    · exact absurd (mem_filter.1 hg).2 (lt_irrefl 0)
  choose R hR hR4 using hR
  have hw0 : ∀ i g, g ∉ R i → w i g = 0 := fun i g hg => by
    by_contra h; exact hg (hR i (mem_filter.2 ⟨mem_univ g, Nat.pos_of_ne_zero h⟩))
  let u : A → G' → ℕ := fun i g => if g ∈ R i then N * w i g + 2 ^ ix g else 0
  have hu : ∀ i S, ∑ g ∈ S, u i g = N * ∑ g ∈ S, w i g + t (S ∩ R i) := fun i S => by
    have : ∀ g ∈ S, u i g = N * w i g + if g ∈ R i then 2 ^ ix g else 0 := fun g _ => by
      by_cases h : g ∈ R i
      · simp only [u, if_pos h]
      · simp only [u, if_neg h, hw0 i g h]; simp
    rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter]
  have hord : ∀ i (S T : Finset G'), ∑ g ∈ S, w i g < ∑ g ∈ T, w i g → ∑ g ∈ S, u i g < ∑ g ∈ T, u i g := fun i S T h => by
    rw [hu, hu]
    have h1 := htN (S ∩ R i)
    have h2 : N * (∑ g ∈ S, w i g + 1) ≤ N * ∑ g ∈ T, w i g := Nat.mul_le_mul_left N h
    rw [Nat.mul_add, Nat.mul_one] at h2; omega
  have huinj : ∀ i (S T : Finset G'), S ⊆ R i → T ⊆ R i → ∑ g ∈ S, u i g = ∑ g ∈ T, u i g → S = T := fun i S T hS hT e => by
    rw [hu, hu, inter_eq_left.2 hS, inter_eq_left.2 hT] at e
    refine htinj S T ?_
    have := congrArg (· % N) e
    simpa only [Nat.mul_add_mod, Nat.mod_eq_of_lt (htN _)] using this
  have hnm := fun i => exists_names (u i) (R i) (fun x hx y hy e => singleton_injective
    (huinj i {x} {y} (singleton_subset_iff.2 hx) (singleton_subset_iff.2 hy) (by simpa using e))) (hR4 i)
  choose a b c d hRe hab hbc hcd using hnm
  refine ⟨⟨u, a, b, c, d, fun i g => ?_, hab, hbc, hcd, fun i => ?_, fun i S T hS hT => huinj i S T (hRe i ▸ hS) (hRe i ▸ hT)⟩, hord, fun X hX => ?_⟩
  · have : 0 < u i g ↔ g ∈ R i := by
      by_cases h : g ∈ R i
      · simp only [u, if_pos h, h, iff_true]; positivity
      · simp [u, h]
    rw [this, hRe]; simp
  · -- the agent is still balanced
    have hbd : b i ≠ c i ∧ b i ≠ d i ∧ c i ≠ d i ∧ a i ≠ b i ∧ a i ≠ c i ∧ a i ≠ d i := by
      have h1 := hab i; have h2 := hbc i; have h3 := hcd i
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> have := congrArg (u i) e <;> omega
    have hs : ∑ g ∈ ({b i, c i, d i} : Finset G'), u i g = u i (b i) + u i (c i) + u i (d i) := by
      rw [sum_insert (by simp [hbd.1, hbd.2.1]), sum_pair hbd.2.2.1, add_assoc]
    have hs1 : ∑ g ∈ ({a i} : Finset G'), u i g = u i (a i) := sum_singleton _ _
    rw [← hs, ← hs1]
    refine hord i _ _ ?_
    rw [sum_singleton]
    -- the best good is relevant
    have hapos : 0 < w i (a i) := by
      by_contra h0
      obtain ⟨g, hg⟩ := (hc i).1
      have hgR : Sum.inl g ∈ R i := hR i (mem_filter.2 ⟨mem_univ _, hg⟩)
      have h1 := hord i {a i} {Sum.inl g} (by
        rw [sum_singleton, sum_singleton]
        have : w i (Sum.inl g) = v i g := rfl
        omega)
      rw [sum_singleton, sum_singleton] at h1
      have h2 := hab i; have h3 := hbc i; have h4 := hcd i
      rw [hRe] at hgR
      simp only [mem_insert, mem_singleton] at hgR
      rcases hgR with e | e | e | e <;> rw [e] at h1 <;> omega
    have hsum : ∑ g ∈ ({b i, c i, d i} : Finset G'), w i g = ∑ g ∈ univ.erase (a i), w i g := by
      refine sum_subset (fun g hg => ?_) fun g h1 h2 => hw0 i g fun h3 => ?_
      · refine mem_erase.2 ⟨fun e => ?_, mem_univ g⟩
        rw [e] at hg; simp [hbd] at hg
      · rw [hRe] at h3
        rcases mem_insert.1 h3 with e | h3
        exacts [(mem_erase.1 h1).1 e, h2 h3]
    rw [hsum]
    generalize a i = a' at hapos
    rcases a' with g | g
    · have h1 := (hc i).2 g hapos
      have h2 := add_sum_erase univ (w i) (mem_univ (Sum.inl g))
      have h3 := add_sum_erase univ (v i) (mem_univ g)
      have h4 : ∑ g, w i g = ∑ g, v i g := by rw [Fintype.sum_sum_type]; simp [w]
      have h5 : w i (Sum.inl g) = v i g := rfl
      omega
    · exact absurd hapos (by simp [w])
  · intro i j hij h hh
    by_contra hlt
    have key : ∀ S : Finset G', ∑ g ∈ S, w i g = ∑ g ∈ univ.filter (fun g => Sum.inl g ∈ S), v i g := fun S => by
      have h1 : ∑ g ∈ S, w i g = ∑ g, if g ∈ S then w i g else 0 := by simp
      rw [h1, Fintype.sum_sum_type, sum_filter]
      simp [w]
    refine absurd (hX i j hij (Sum.inl h) hh) (not_le.2 (hord i _ _ ?_))
    rw [key, key]
    refine lt_of_eq_of_lt ?_ ((not_le.1 hlt).trans_eq ?_)
    · refine sum_congr ?_ fun _ _ => rfl
      ext g; simp
    · refine sum_congr ?_ fun _ _ => rfl
      ext g; simp

/-- `J` is a reduced form of the instance `v`. Its agents are agents of `v` (by `ea`), its goods are goods of `v` or were added (`eg g = none`),
strict comparisons between sums of values stay, and every EFX₀ allocation `X` of `J` gives one of `v`. -/
structure Reduced {A G A' G' : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Fintype A'] [DecidableEq A']
    [Fintype G'] [DecidableEq G'] (v : A → G → ℕ) (J : Core A' G') (ea : A' ↪ A) (eg : G' → Option G) : Prop where
  inj : ∀ g g' h, eg g = some h → eg g' = some h → g = g'
  order : ∀ i (S T : Finset G'), ∑ g ∈ S, (eg g).elim 0 (v (ea i)) < ∑ g ∈ T, (eg g).elim 0 (v (ea i)) → ∑ g ∈ S, J.v i g < ∑ g ∈ T, J.v i g
  back : ∀ X : G' → A', EFX0G J.v X → ∃ Y : G → A, EFX0G v Y ∧ ∀ g h, eg g = some h → Y h = ea (X g)

/-- the case in which all agents are balanced -/
theorem reduced_of_balanced {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] (v : A → G → ℕ)
    (h4 : AtMost4 v) (hc : ∀ i, Balanced v i) : ∃ J : Core A (G ⊕ Fin 4), Reduced v J (.refl _) (Sum.elim some fun _ => none) := by
  obtain ⟨J, h5, h6⟩ := core_of_balanced A G v h4 hc
  have e : ∀ i, (fun g : G ⊕ Fin 4 => (Sum.elim some (fun _ => none) g : Option G).elim 0 (v i)) = Sum.elim (v i) 0 := fun i => by
    funext g; cases g <;> rfl
  refine ⟨J, ⟨?_, fun i S T hST => h5 i S T ?_, fun X hX => ⟨X ∘ Sum.inl, h6 X hX, ?_⟩⟩⟩
  · rintro (g | g) (g' | g') h h1 h2 <;> simp at h1 h2
    rw [h1, h2]
  · rw [← e i]; exact hST
  · rintro (g | g) h hg <;> simp at hg
    rw [hg]; rfl
/-- **Lemma 3.1**. If one agent is left, it takes everything, and the reduced instance has no agents and no goods. -/
theorem reduce (n : ℕ) : ∀ (A G : Type) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] [Nonempty A] (v : A → G → ℕ),
    Fintype.card A = n → AtMost4 v → ∃ (A' G' : Type) (_ : Fintype A') (_ : DecidableEq A') (_ : Fintype G') (_ : DecidableEq G')
      (J : Core A' G') (ea : A' ↪ A) (eg : G' → Option G), Reduced v J ea eg ∧ (2 ≤ Fintype.card A' ∨ (IsEmpty A' ∧ IsEmpty G')) ∧
      (2 ≤ Fintype.card A → (∀ i, Balanced v i) → (Function.Surjective ea ∧ ∀ h, ∃ g, eg g = some h)) := by
  classical
  induction n with
  | zero => intro A G _ _ _ _ hA v h0; exact absurd h0 (Fintype.card_pos).ne'
  | succ n ih =>
    intro A G _ _ _ _ hA v h0 h4
    by_cases h2 : 2 ≤ Fintype.card A
    swap
    · -- one agent is left
      have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.1 (by omega)
      let J : Core Empty Empty := ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
        fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩
      refine ⟨Empty, Empty, inferInstance, inferInstance, inferInstance, inferInstance, J, ⟨fun i => i.elim, fun i => i.elim⟩, fun g => g.elim,
        ⟨fun g => g.elim, fun i => i.elim, fun X _ => ⟨fun _ => hA.some, fun i j hij => absurd (Subsingleton.elim i j) hij, fun g => g.elim⟩⟩,
        .inr ⟨inferInstance, inferInstance⟩, fun h => absurd h h2⟩
    by_cases hc : ∀ i, Balanced v i
    · obtain ⟨J, hJ⟩ := reduced_of_balanced v h4 hc
      exact ⟨A, G ⊕ Fin 4, inferInstance, inferInstance, inferInstance, inferInstance, J, .refl _, Sum.elim some fun _ => none, hJ, .inl h2,
        fun _ _ => ⟨Function.surjective_id, fun h => ⟨.inl h, rfl⟩⟩⟩
    · -- an agent that is not balanced leaves
      obtain ⟨i₀, hi₀⟩ := not_forall.1 hc
      obtain ⟨M, hM, hMv⟩ := exists_step v i₀ hi₀
      have hcard : Fintype.card {j // j ≠ i₀} = n := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
      have hne : Nonempty {j // j ≠ i₀} := Fintype.card_pos_iff.1 (by omega)
      obtain ⟨A', G', i1, i2, i3, i4, J, ea, eg, hJ, h5, -⟩ := ih {j // j ≠ i₀} {g // g ∉ M} (fun i g => v i g) hcard (fun i => by
        refine le_trans ?_ (h4 i)
        rw [← card_map (Function.Embedding.subtype _)]
        refine card_le_card fun g hg => ?_
        obtain ⟨g', h1, rfl⟩ := mem_map.1 hg
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2⟩)
      have e : ∀ i g, ((eg g).map Subtype.val).elim 0 (v (ea i)) = (eg g).elim 0 (fun g => v (ea i) g) := fun i g => by cases eg g <;> rfl
      refine ⟨A', G', i1, i2, i3, i4, J, ea.trans (Function.Embedding.subtype _), fun g => (eg g).map Subtype.val, ⟨fun g g' h h1 h2 => ?_,
        fun i S T hST => ?_, fun X hX => ?_⟩, h5, fun _ h => absurd h hc⟩
      · obtain ⟨k, h3, rfl⟩ := Option.map_eq_some_iff.1 h1
        obtain ⟨k', h6, h7⟩ := Option.map_eq_some_iff.1 h2
        exact hJ.inj g g' k h3 (Subtype.val_injective h7 ▸ h6)
      · refine hJ.order i S T ?_
        simpa only [Function.Embedding.trans_apply, Function.Embedding.coe_subtype, e] using hST
      · obtain ⟨Y, hY, hYe⟩ := hJ.back X hX
        obtain ⟨Z, hZ, hZe⟩ := reduce_step v i₀ M hM hMv Y hY
        refine ⟨Z, hZ, fun g h hg => ?_⟩
        obtain ⟨k, h3, rfl⟩ := Option.map_eq_some_iff.1 hg
        rw [hZe k k.2, hYe g k h3]; rfl

end EFX.K4
