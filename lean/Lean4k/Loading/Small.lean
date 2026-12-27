import Lean4k.Loading.Full
/-! # Loading: the small agents (second part of Lemma 6.6) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- if all loose goods are held, and no bundle strictly contains an edge of another agent, then there is a split -/
theorem split_of (P : State A G) (hP : I.IsState P) (hb : A → Finset G) (h1 : ∀ i j, i ≠ j → Disjoint (hb i) (hb j)) (h0 : ∀ i, hb i ⊆ J P)
    (h2 : ∀ g ∈ J P, ∃ i, g ∈ hb i) (h3 : ∀ i j T, i ≠ j → I.IsEdge j (P j) T → ¬ T ⊂ P i ∪ hb i) : I.HasSplit P := by
  have hx : ∀ g, ∃ i, g ∈ P i ∪ hb i := fun g => by
    by_cases h : g ∈ J P
    · obtain ⟨i, hi⟩ := h2 g h; exact ⟨i, mem_union_right _ hi⟩
    · rw [mem_J] at h; push Not at h; obtain ⟨i, hi⟩ := h; exact ⟨i, mem_union_left _ hi⟩
  choose X hX using hx
  have key : ∀ i g, g ∈ P i ∪ hb i → X g = i := by
    intro i g hg
    by_contra hne
    rcases mem_union.1 hg with h | h <;> rcases mem_union.1 (hX g) with h' | h'
    · exact disjoint_left.1 (hP.disj _ _ hne) h' h
    · exact (mem_J P g).1 (h0 _ h') i h
    · exact (mem_J P g).1 (h0 _ h) _ h'
    · exact disjoint_left.1 (h1 _ _ hne) h' h
  refine ⟨X, fun i g hg => key i g (mem_union_left _ hg), fun i j T hij hE hss => h3 i j T hij hE ?_⟩
  have : (univ.filter fun g => X g = i) = P i ∪ hb i := by
    ext g; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h ▸ hX g, key i g⟩
  rwa [← this]

/-- the agents `j` of `U` take one good of `K_j` each, as long as the rest `X` of the bundle `B ∪ Z` strictly contains `K_j` -/
theorem take_apart (B Z : Finset G) (hB : B.card ≤ 1) (U : Finset A) (hU : ∀ j ∈ U, I.Mild j) :
    ∃ (X : Finset G) (q : A → Finset G), B ⊆ X ∧ X ⊆ B ∪ Z ∧ (∀ j, q j ⊆ Z ∧ (q j).card ≤ 1 ∧ Disjoint (q j) X ∧ (j ∉ U → q j = ∅)) ∧
      (∀ i j, i ≠ j → Disjoint (q i) (q j)) ∧ (∀ g ∈ B ∪ Z, g ∈ X ∨ ∃ j, g ∈ q j) ∧ ∀ j ∈ U, ¬ I.K j ⊂ X := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨B ∪ Z, fun _ => ∅, subset_union_left, subset_rfl, by simp, by simp, fun g hg => Or.inl hg, by simp⟩
  | insert u U hu ih =>
    obtain ⟨X, q, h1, h2, h3, h4, h5, h6⟩ := ih fun j hj => hU j (mem_insert_of_mem hj)
    by_cases hK : I.K u ⊂ X
    swap
    · refine ⟨X, q, h1, h2, fun j => ⟨(h3 j).1, (h3 j).2.1, (h3 j).2.2.1, fun h => (h3 j).2.2.2 fun h' => h (mem_insert_of_mem h')⟩, h4, h5, fun j hj => ?_⟩
      rcases mem_insert.1 hj with rfl | hj
      exacts [hK, h6 j hj]
    obtain ⟨g, hg, hgB⟩ : ∃ g ∈ I.K u, g ∉ B := by
      by_contra hc
      push Not at hc
      have := card_le_card (show I.K u ⊆ B from hc)
      rw [I.K_card u (hU u (mem_insert_self _ _)).1] at this; omega
    have hgX := hK.1 hg
    have hqu : q u = ∅ := (h3 u).2.2.2 hu
    have hgq : ∀ j, g ∉ q j := fun j hj => disjoint_left.1 (h3 j).2.2.1 hj hgX
    refine ⟨X.erase g, Function.update q u {g}, fun x hx => mem_erase.2 ⟨fun e => hgB (e ▸ hx), h1 hx⟩, (erase_subset _ _).trans h2, fun j => ?_,
      fun i j hij => ?_, fun x hx => ?_, fun j hj hss => ?_⟩
    · by_cases hj : j = u
      · subst hj
        rw [Function.update_self]
        exact ⟨singleton_subset_iff.2 ((mem_union.1 (h2 hgX)).resolve_left hgB), by simp, by simp, fun h => absurd (mem_insert_self _ _) h⟩
      · rw [Function.update_of_ne hj]
        exact ⟨(h3 j).1, (h3 j).2.1, disjoint_of_subset_right (erase_subset _ _) (h3 j).2.2.1, fun h => (h3 j).2.2.2 fun h' => h (mem_insert_of_mem h')⟩
    · by_cases hi : i = u
      · subst hi; rw [Function.update_self, Function.update_of_ne hij.symm]; exact disjoint_singleton_left.2 (hgq j)
      · by_cases hj : j = u
        · subst hj; rw [Function.update_self, Function.update_of_ne hi]; exact disjoint_singleton_right.2 (hgq i)
        · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact h4 i j hij
    · by_cases hxg : x = g
      · exact Or.inr ⟨u, by rw [Function.update_self, hxg]; exact mem_singleton_self _⟩
      · rcases h5 x hx with h | ⟨j, hj⟩
        · exact Or.inl (mem_erase.2 ⟨hxg, h⟩)
        · exact Or.inr ⟨j, by rw [Function.update_of_ne fun e => by subst e; rw [hqu] at hj; simp at hj]; exact hj⟩
    · rcases mem_insert.1 hj with rfl | hj
      · exact notMem_erase g X (hss.1 hg)
      · exact h6 j hj (lt_of_lt_of_le hss (erase_subset _ _))

variable {I} {P : State A G} {C : A → Option (A × G)} {s : A → A} {l : Ld A G} {H : A → Finset G}

/-- an edge of an agent other than `m`, strictly contained in `X`, that strictly contains no edge of an agent other than `m` -/
theorem exists_min_edge (m : A) (X : Finset G) (h : ∃ y T, y ≠ m ∧ I.IsEdge y (P y) T ∧ T ⊂ X) :
    ∃ x T, x ≠ m ∧ I.IsEdge x (P x) T ∧ T ⊂ X ∧ ∀ y T', y ≠ m → I.IsEdge y (P y) T' → ¬ T' ⊂ T := by
  classical
  obtain ⟨y, T, h1, h2, h3⟩ := h
  obtain ⟨T₀, h0, hmin⟩ := exists_min_image (univ.filter fun T => ∃ y, y ≠ m ∧ I.IsEdge y (P y) T ∧ T ⊂ X) card ⟨T, by simp; exact ⟨y, h1, h2, h3⟩⟩
  simp only [mem_filter, mem_univ, true_and] at h0 hmin
  obtain ⟨x, a1, a2, a3⟩ := h0
  exact ⟨x, T₀, a1, a2, a3, fun y T' b1 b2 b3 => by have := hmin T' ⟨y, b1, b2, b3.trans a3⟩; have := card_lt_card b3; omega⟩

/-- a soft agent takes an edge `K` from `J`: the walk contradicts landing (b) if no released agent is an end of landings from `x` -/
theorem Load.soft_takes (L : I.Load P C l) (hP : I.Maximal P) (hs : I.Succ P s) (ac : I.Acyc P s l) (hH : I.Hold P C l H) (x : A)
    (hx : I.Soft P x) (hK : I.K x ⊆ pile P H) (m : A) (hr : I.Reach P s l x m) (hm : m ∈ l.L) (hR : m ∉ l.R) (hno : ∀ y, ¬ I.Lands P l m y) : False := by
  obtain ⟨v, hv, hv'⟩ := (ac x).end
  have hKJ : I.K x ⊆ J P := hK.trans (filter_subset _ _)
  obtain ⟨n, P', e, _, R⟩ := L.open hP hs hv hv' (I.K x) hKJ
    (fun z T => I.small_ok P _ (I.K_card x hx.1.1).le (fun g hg => hP.valid.v1 g (hKJ hg)) z T)
    (fun z _ hz => L.pile_gift hP.toRegular hH hv' (hK.trans subset_union_right) z hz) (Or.inl hx.edge_K)
    (fun hl _ => absurd hl.frozen hx.2.1) (fun z hz _ hl hss => by
      have := card_lt_card hss; rw [I.K_card _ hl.1.1, I.K_card x hx.1.1] at this; omega)
  exact L.land_run hP hs R (e ▸ hv') hr hm hR hno

/-- one more small agent -/
theorem small_step (hO : I.Optimal P) (hns : ¬ I.HasSplit P) (hC : I.CSys P C) (hg : nC C = I.gam P) (hs : I.Succ P s)
    (L : I.Load P C l) (hH : I.Hold P C l H) (ac : I.Acyc P s l) (hR : l.R = ∅) (m : A) (hm : I.Small P m) (hmL : m ∉ l.L) :
    ∃ l' H', I.Load P C l' ∧ I.Hold P C l' H' ∧ I.Acyc P s l' ∧ l'.R = ∅ ∧ l'.L = insert m l.L := by
  classical
  have hP := hO.maximal
  have hreg := hP.toRegular
  have st := hreg.valid.toIsState
  have rel : ∀ z, z ∉ l.R := fun z h => by rw [hR] at h; simp at h
  have hmA : ¬ I.Act P l m := fun h => h.elim hmL hm.1
  have pJ : pile P H ⊆ J P := filter_subset _ _
  have mF : ¬ I.Full P C m := hm.not_full hC
  -- the bundle `X`
  set U : Finset A := univ.filter fun j => I.Soft P j ∧ j ∉ l.L ∧ j ≠ m with hU
  have mU : ∀ j, j ∈ U ↔ I.Soft P j ∧ j ∉ l.L ∧ j ≠ m := by simp [hU]
  obtain ⟨X, q, x1, x2, x3, x4, x5, x6⟩ := I.take_apart (P m) (pile P H) hm.2 U fun j hj => ((mU j).1 hj).1.1
  have hX : ∃ y T, y ≠ m ∧ I.IsEdge y (P y) T ∧ T ⊂ X := by
    by_contra hno
    push Not at hno
    have qU : ∀ j, j ∉ U → q j = ∅ := fun j => (x3 j).2.2.2
    have qm : q m = ∅ := qU m fun h => ((mU m).1 h).2.2 rfl
    have Hm : H m = ∅ := hH.out m hmL
    have hqH : ∀ i j, Disjoint (q i) (H j) := fun i j => disjoint_left.2 fun g hg hg' => ((mem_pile P H g).1 ((x3 i).1 hg)).2 j hg'
    have hXH : ∀ j, Disjoint (X \ P m) (H j) := fun j => disjoint_left.2 fun g hg hg' => by
      have := (mem_sdiff.1 hg); exact ((mem_pile P H g).1 ((mem_union.1 (x2 this.1)).resolve_left this.2)).2 j hg'
    refine hns (I.split_of P st (fun i => if i = m then X \ P m else H i ∪ q i) (fun i j hij => ?_) (fun i => ?_) (fun g hg => ?_) fun i j T hij hE => ?_)
    · by_cases hi : i = m
      · have hj : j ≠ m := fun e => hij (hi.trans e.symm)
        rw [if_pos hi, if_neg hj, disjoint_union_right]
        exact ⟨hXH j, (disjoint_of_subset_right sdiff_subset (x3 j).2.2.1).symm⟩
      · by_cases hj : j = m
        · rw [if_neg hi, if_pos hj, disjoint_union_left]
          exact ⟨(hXH i).symm, disjoint_of_subset_right sdiff_subset (x3 i).2.2.1⟩
        · rw [if_neg hi, if_neg hj, disjoint_union_left, disjoint_union_right, disjoint_union_right]
          exact ⟨⟨hH.disj i j hij, (hqH j i).symm⟩, hqH i j, x4 i j hij⟩
    · by_cases hi : i = m
      · rw [if_pos hi]; exact fun g hg => pJ ((mem_union.1 (x2 (mem_sdiff.1 hg).1)).resolve_left (mem_sdiff.1 hg).2)
      · rw [if_neg hi]; exact union_subset (hH.sub i) ((x3 i).1.trans pJ)
    · by_cases hp : g ∈ pile P H
      · rcases x5 g (mem_union_right _ hp) with h | ⟨j, hj⟩
        · exact ⟨m, by rw [if_pos rfl]; exact mem_sdiff.2 ⟨h, (mem_J P g).1 hg m⟩⟩
        · exact ⟨j, by rw [if_neg fun e => by subst e; rw [qm] at hj; simp at hj]; exact mem_union_right _ hj⟩
      · rw [mem_pile] at hp; push Not at hp
        obtain ⟨i, hi⟩ := hp hg
        exact ⟨i, by rw [if_neg fun e => by subst e; rw [Hm] at hi; simp at hi]; exact mem_union_left _ hi⟩
    · by_cases hi : i = m
      · subst hi; rw [if_pos rfl, union_sdiff_of_subset x1]; exact hno j T (Ne.symm hij) hE
      · rw [if_neg hi]
        by_cases hu : i ∈ U
        · have h := (mU i).1 hu
          rw [hH.out i h.2.1, empty_union]
          refine (I.kinds_a P hreg i h.1.2.1).2.2 _ (union_subset_union subset_rfl ((x3 i).1.trans pJ)) ?_ j T hE
          have := card_union_le (P i) (q i); have := (x3 i).2.1; have := h.1.small.2; omega
        · rw [qU i hu, union_empty]; exact hH.l1 i j T (Ne.symm hij) hE
  obtain ⟨x, T, hxm, hE, hTX, hmin⟩ := exists_min_edge m X hX
  have hTs : T ⊆ P m ∪ pile P H := hTX.1.trans x2
  have hTs' : T ⊆ P m ∪ J P := hTs.trans (union_subset_union subset_rfl pJ)
  have hT2 := I.two_goods P hreg.valid m hm.1 x T hE hTs'
  have hsoft : I.Soft P x → T = I.K x ∧ x ∈ l.L := fun h => by
    have e := (I.soft_of_two P x (Or.inl h) T hE hT2).2
    refine ⟨e, ?_⟩
    by_contra hx
    exact x6 x ((mU x).2 ⟨h, hx, hxm⟩) (e ▸ hTX)
  by_cases hmeet : ∃ g ∈ T, g ∈ P m
  swap
  · -- `T ∩ B_m = ∅`
    exfalso
    have hTZ : T ⊆ pile P H := fun g hg => (mem_union.1 (hTs hg)).resolve_left fun h => hmeet ⟨g, hg, h⟩
    rcases loose_edges hP hs x T hE (hTZ.trans pJ) with ⟨h, e⟩ | ⟨j, hj, hjT⟩
    · obtain ⟨m', a1, _, a3, a4⟩ := L.land_end x (hsoft h).2 h
      exact L.soft_takes hP hs ac hH x h (e ▸ hTZ) m' (lands_reach a3) a1 (rel m') a4
    · obtain rfl : j = m := by by_contra hne; exact hmin j _ hne hj.edge_K hjT
      have hKZ : I.K j ⊆ pile P H := hjT.1.trans hTZ
      have hKc := I.K_card j hj.1.1
      obtain ⟨n, P', e, _, R⟩ := L.open hP hs (WReach.refl j) hmA (I.K j) (hKZ.trans pJ)
        (fun z T => I.small_ok P _ hKc.le (fun g hg => hP.valid.v1 g (pJ (hKZ hg))) z T)
        (fun z _ hz => L.pile_gift hreg hH hmA (hKZ.trans subset_union_right) z hz) (Or.inl hj.edge_K)
        (fun hl _ => absurd hl.frozen hj.2.1) (fun z hz => absurd hz (rel z))
      obtain ⟨hR', hSig, hM⟩ := R.main hP hs
      -- only `j` moves
      have hn : n = 0 := by
        by_contra hn
        exact hmA (‹∀ i, i < n → I.Act P l ((nx s l)^[i] j)› 0 (Nat.pos_of_ne_zero hn))
      subst hn
      have ej : P' j = I.K j := (hM 0 (by omega)).2
      have eo : ∀ z, z ≠ j → P' z = P z := fun z hz => R.out z fun i hi e => hz (by
        obtain rfl : i = 0 := by omega
        exact e.symm)
      have hC' : I.CSys P' C := by
        refine I.commits_survive hP hs R C hC fun m₁ x₁ e₁ hc => ⟨fun i hi e => ?_, fun i hi => ?_, fun i hi hl => ?_⟩
        · obtain rfl : i = 0 := by omega
          have hf := (L.full m₁ (.com m₁ (by rw [hc]; simp))).1
          have e : j = m₁ := e
          exact hmL (e ▸ hf)
        · obtain rfl : i = 0 := by omega
          refine disjoint_left.2 fun g hg hg' => ?_
          have hf := L.full m₁ (.com m₁ (by rw [hc]; simp))
          have hd := L.pile_gift hreg hH hmA (hKZ.trans subset_union_right) m₁ (Or.inl hf.1)
          rw [gift_load hf.1 hf.2.1, (hf.2.2.1 _ _ hc).2] at hd
          exact disjoint_left.1 hd hg hg'
        · obtain rfl : i = 0 := by omega
          exact absurd (show I.Leader P j from hl).frozen hj.2.1
      -- the new commit
      obtain ⟨e₀, he₀, heK⟩ := exists_of_ssubset hjT
      have hTe : insert e₀ (I.K j) = T := eq_of_subset_of_card_le (insert_subset he₀ hjT.1) (by
        rw [card_insert_of_notMem heK, hKc]; exact I.edge_card _ _ _ (hreg.adm x) hE)
      have hcom : I.IsCommit P' j x e₀ := by
        have hlz : I.Lazy P' j := ⟨hj.1, ej⟩
        refine ⟨Or.inl hlz, (mem_J P' e₀).2 fun z hz => ?_, hxm, by rw [ej, hTe, eo x hxm]; exact hE, fun y T' hy hE' => ?_, fun hp => absurd hlz hp.2.2⟩
        · by_cases hzj : z = j
          · rw [hzj, ej] at hz; exact heK hz
          · rw [eo z hzj] at hz; exact (mem_J P e₀).1 (pJ (hTZ he₀)) z hz
        · rw [ej, hTe]; rw [eo y hy] at hE'; exact hmin y T' hy hE'
      have hnone : C j = none := by
        by_contra h; exact mF (.com j h)
      have hC2 := hC'.add hcom fun m' x' e' hc h => commit_held L hC hH hc (by rw [h]; exact hTZ he₀)
      have h1 := I.nC_le_gam P' _ hC2
      rw [nC_add C j _ hnone] at h1
      exact hO.max P' hR' (Or.inr ⟨hSig.symm, Or.inl (by omega)⟩)
  -- `T` meets `B_m`
  obtain ⟨g₀, hg₀, hg₀'⟩ := hmeet
  have hBT : P m ⊆ T := fun g hg => card_le_one.1 hm.2 g₀ hg₀' g hg ▸ hg₀
  have hTJ : ∀ g ∈ T, g ∈ J P → g ∈ pile P H := fun g hg hJ => (mem_union.1 (hTs hg)).resolve_left ((mem_J P g).1 hJ m)
  have L' := L.add (v := m) (x := x) (T := T) hmL (Or.inl hm) hxm hE hTs' ⟨g₀, hg₀, hg₀'⟩ hmin
    (fun m' hm' hr => disjoint_left.2 fun g hg hg' => by
      obtain ⟨i, hi⟩ := hH.cov m' hm' hr g hg'
      exact ((mem_pile P H g).1 (hTJ g (mem_inter.1 hg).1 (mem_inter.1 hg).2)).2 i hi)
    (fun _ => ⟨hBT, fun h => (hsoft h).2⟩) (fun m' h => absurd h (rel m')) (fun hp => by have := hp.1; have := hm.2; omega)
  have hnr : ¬ I.Reach P s l x m := fun hr => by
    obtain ⟨n, P', e, _, R⟩ := L.close hP hs hr hmA hxm T hTs' hmin (fun hM => absurd hm hM.not_small)
      (fun z _ hz => L.pile_gift hreg hH hmA hTs z hz) (Or.inl hE) (fun hl h => absurd hE (hl.not_edge _ (Or.inl h))) (fun z hz => absurd hz (rel z))
    have h := (R.two_goods hP hs 0 (by omega) hE hT2).1
    obtain ⟨m', a1, _, a3, a4⟩ := L.land_end x (hsoft h).2 h
    exact L.land_run hP hs R (e ▸ hmA) (lands_reach a3) a1 (rel m') a4
  have hu : ∀ i, i ≠ m → Function.update H m (T ∩ J P) i = H i := fun i hi => Function.update_of_ne hi _ _
  have hTd : ∀ j, Disjoint (T ∩ J P) (H j) := fun j => disjoint_left.2 fun g hg hg' =>
    ((mem_pile P H g).1 (hTJ g (mem_inter.1 hg).1 (mem_inter.1 hg).2)).2 j hg'
  refine ⟨l.add m x T, Function.update H m (T ∩ J P), L', ⟨fun i => ?_, fun i j hij => ?_, fun i y T' hy hE' => ?_, fun i hi => ?_, fun i hi hr g hg => ?_,
    fun i hf => ?_, fun i hi h hr => ?_⟩, ac.add hmA hnr, hR, rfl⟩
  · by_cases hi : i = m
    · subst hi; rw [Function.update_self]; exact inter_subset_right
    · rw [hu i hi]; exact hH.sub i
  · by_cases hi : i = m
    · subst hi; rw [Function.update_self, hu j hij.symm]; exact hTd j
    · by_cases hj : j = m
      · subst hj; rw [Function.update_self, hu i hi]; exact (hTd i).symm
      · rw [hu i hi, hu j hj]; exact hH.disj i j hij
  · by_cases hi : i = m
    · subst hi; rw [Function.update_self]
      exact fun hss => hmin y T' hy hE' (lt_of_lt_of_le hss (union_subset hBT inter_subset_left))
    · rw [hu i hi]; exact hH.l1 i y T' hy hE'
  · simp only [Ld.add, mem_insert, not_or] at hi
    rw [hu i hi.1]; exact hH.out i hi.2
  · simp only [Ld.add] at hi hr hg
    by_cases him : i = m
    · subst him; rw [Function.update_self] at hg; exact ⟨i, by rw [Function.update_self]; exact hg⟩
    · rw [Function.update_of_ne him] at hg
      obtain ⟨k, hk⟩ := hH.cov i ((mem_insert.1 hi).resolve_left him) hr g hg
      exact ⟨k, by rw [hu k fun e => by rw [e, hH.out m hmL] at hk; simp at hk]; exact hk⟩
  · have him : i ≠ m := fun e => mF (e ▸ hf)
    simp only [Ld.add]; rw [hu i him, Function.update_of_ne him]; exact hH.full i hf
  · simp only [Ld.add] at hi hr ⊢
    by_cases him : i = m
    · subst him; rw [Function.update_self, Function.update_self]
    · rw [hu i him, Function.update_of_ne him]; exact hH.small i ((mem_insert.1 hi).resolve_left him) h hr

/-- **loading the small agents**: there is a loading in which exactly the full agents and all small agents are loaded, nobody is released, and no
walk returns -/
theorem small_load (hO : I.Optimal P) (hns : ¬ I.HasSplit P) (hC : I.CSys P C) (hg : nC C = I.gam P) (hs : I.Succ P s) :
    ∃ l H, I.Load P C l ∧ I.Hold P C l H ∧ I.Acyc P s l ∧ l.R = ∅ ∧ ∀ m, m ∈ l.L ↔ I.Full P C m ∨ I.Small P m := by
  classical
  have key : ∀ S : Finset A, (∀ m ∈ S, I.Small P m) →
      ∃ l H, I.Load P C l ∧ I.Hold P C l H ∧ I.Acyc P s l ∧ l.R = ∅ ∧ ∀ m, m ∈ l.L ↔ I.Full P C m ∨ m ∈ S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨l, H, h1, h2, h3, h4, h5⟩ := full_load hO.maximal hC hs
      exact ⟨l, H, h1, h2, h3, h4, by simpa using h5⟩
    | insert m S hm ih =>
      intro hS
      obtain ⟨l, H, h1, h2, h3, h4, h5⟩ := ih fun j hj => hS j (mem_insert_of_mem hj)
      have h := hS m (mem_insert_self _ _)
      obtain ⟨l', H', a1, a2, a3, a4, a5⟩ := small_step hO hns hC hg hs h1 h2 h3 h4 m h fun h' => ((h5 m).1 h').elim (h.not_full hC) hm
      refine ⟨l', H', a1, a2, a3, a4, fun j => ?_⟩
      rw [a5, mem_insert, h5 j, mem_insert]; tauto
  obtain ⟨l, H, h1, h2, h3, h4, h5⟩ := key (univ.filter fun m => I.Small P m) (by simp)
  exact ⟨l, H, h1, h2, h3, h4, by simpa using h5⟩

end Core
end EFX.K4
