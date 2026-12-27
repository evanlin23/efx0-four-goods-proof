import Lean4k.MainAgents.Conflict
/-! # The main agents: Steps 4 and 5, and Proposition 7.3 (one more main agent) -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable {I : Core A G} {P : State A G} {C : A → Option (A × G)} {s : A → A} {l : Ld A G} {H : A → Finset G} {v x : A} {Y T : Finset G} {g : G}

/-- the next agent of an agent that is loaded or frozen has an edge -/
theorem Load.live_nx (L : I.Load P C l) (hs : I.Succ P s) {y : A} (hy : I.Act P l y) : I.Live P (nx s l y) := by
  rcases hy with h | h
  · rw [nx_load h]; exact I.live_of_edge P _ _ (L.edge y h)
  · rw [L.nx_frozen h]
    obtain ⟨g, hg, hn⟩ := h
    exact I.live_of_edge P _ _ (hs y g hg hn).1

/-- **Step 5**: a walk ends at a main agent that is not loaded, if all small agents are loaded -/
theorem Load.end_main (L : I.Load P C l) (hs : I.Succ P s) (ac : I.Acyc P s l) (sm : ∀ m, I.Small P m → m ∈ l.L) (y : A) (hy : I.Act P l y) :
    ∃ v', I.Reach P s l y v' ∧ ¬ I.Act P l v' ∧ I.Main P C v' := by
  obtain ⟨n, h1, h2⟩ := ac y
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by subst h; exact h2 hy
  refine ⟨_, ⟨k + 1, h1, rfl⟩, h2, ?_⟩
  have h3 := L.live_nx hs (h1 k (by omega))
  rw [← Function.iterate_succ_apply' (nx s l) k y] at h3
  rcases I.kinds_c P _ h3 with h | h | h
  · exact absurd (Or.inr h) h2
  · exact absurd (Or.inl (sm _ h)) h2
  · exact ⟨h, fun hf => h2 (Or.inl (L.full _ hf).1)⟩

/-- on a walk, a frozen agent before a low agent is a leader -/
theorem Load.before_low (L : I.Load P C l) (hP : I.Regular P) (hs : I.Succ P s) {y : A} (hy : I.Frozen P y)
    (hu : I.Soft P (nx s l y) ∨ I.Lazy P (nx s l y)) : I.Leader P y := by
  have hlow : I.Low P (nx s l y) := hu.elim (·.low) (·.low)
  rw [L.nx_frozen hy] at hu hlow
  obtain ⟨g, hg, hn⟩ := hy
  have hE := (hs y g hg hn).1
  have e : g = I.a (s y) := by
    rcases hu with h | h
    · rcases (h.edge _).1 hE with e | e
      exacts [singleton_injective e, absurd e.symm (I.K_ne_single _ h.1.1 _)]
    · exact singleton_injective ((h.edge _).1 hE)
  obtain ⟨z, hz, haz⟩ := ((I.kinds_b P hP).1 _ hlow).2
  have : z = y := I.unique_holder P hP.valid.toIsState (g := g) (by rw [hz.2.1, haz, ← e]; exact mem_singleton_self _)
    (by rw [hg]; exact mem_singleton_self _)
  exact this ▸ hz

/-- on a walk, the agent before a lazy agent is a leader -/
theorem Load.before_lazy (L : I.Load P C l) (hP : I.Regular P) (hs : I.Succ P s) {y : A} (hy : I.Act P l y) (hu : I.Lazy P (nx s l y)) :
    I.Leader P y := by
  rcases hy with h | h
  · rw [nx_load h] at hu
    have h1 := (hu.edge _).1 (L.edge y h)
    have h2 := L.two hP y h
    rw [h1, card_singleton] at h2; omega
  · exact L.before_low hP hs h (Or.inr hu)

/-- the exit of a full pair agent is not modest -/
theorem Load.full_exit (L : I.Load P C l) (hC : I.CSys P C) (hP : I.Regular P) {m : A} (hf : I.Full P C m) (hp : I.Pair P m) :
    ¬ I.Modest P C (l.ex m) := by
  have h := L.full m hf
  cases hc : C m with
  | none => exact (h.2.2.2 hc).1
  | some p =>
    have h1 := hC.com m p.1 p.2 hc
    rw [(h.2.2.1 p.1 p.2 hc).1]
    rintro (h2 | ⟨h2, _⟩)
    · exact h1.2.2.2.2.2 hp h2
    · have := h2.1; rw [(h1.shape hP).1, card_singleton] at this; omega

/-- all new stages come from this: a loading as described in which `v` is loaded and every released agent is reached by `v` or reaches it -/
theorem next_stage {l' : Ld A G} {H' : A → Finset G} (M : I.MLoad P C s l') (hH : I.Hold P C l' H') (hs : I.Succ P s) (hvL : v ∈ l'.L)
    (hr : ∀ m ∈ l'.R, I.Reach P s l' m v ∨ I.Reach P s l' v m) : ∃ v', I.Stage P C s l' H' v' := by
  obtain ⟨v', h1, h2, h3⟩ := M.L.end_main hs M.ac M.sm v (Or.inl hvL)
  exact ⟨v', M, hH, h3, fun h => h2 (Or.inl h), fun m hm => (hr m hm).elim (·.trans h1) fun h => h1.end h2 h⟩

/-- Step 2, end: `v` is loaded and released at once -/
theorem Stage.release_v (S : I.Stage P C s l H v) (U : I.Setup P C s) (K : I.Choice P H v Y g T x) (h1 : I.Modest P C x) (h2 : I.tm P x ∈ P v)
    (h3 : I.Leader P x → ∀ m ∈ l.L, m ∉ l.R → ¬ I.K x ⊂ l.T m) (h4 : ¬ I.Reach P s l x v) :
    ∃ v', I.Stage P C s ((l.add v x T).release v) H v' := by
  have L' := S.M.L.add_release S.out S.main.1 K.ne K.edge K.sub_J K.meet K.min h1 h2 h3
  refine next_stage (v := v) ⟨L', S.M.ac.add (T := T) S.act h4, fun m hm => mem_insert_of_mem (S.M.sm m hm), fun m hm hs => ?_⟩ S.hold_release U.suc
    (mem_insert_self _ _) fun m hm => ?_
  · have hm' : m ∈ l.R := (mem_insert.1 hm).resolve_left fun e => S.main.not_soft (e ▸ hs)
    obtain ⟨m₀, a1, a2, a3⟩ := S.M.l7 m hm' hs
    exact ⟨m₀, mem_insert_of_mem a1, a2, a3.lift id fun a b (h : I.Lands P l a b) => (h.add S.out (Or.inl rfl)).2⟩
  · rcases mem_insert.1 hm with rfl | hm
    · exact Or.inl (WReach.refl _)
    · exact Or.inl ((S.reach m hm).add (T := T) S.act)

/-- Step 4, first part: `x` does not reach `v`, and `v` is loaded with the exit `x` and the edge `T` -/
theorem Stage.load_v (S : I.Stage P C s l H v) (U : I.Setup P C s) (K : I.Choice P H v Y g T x) (hB : ¬ (I.Pair P v ∧ P v ⊆ T)) :
    ¬ I.Reach P s l x v ∧ I.MLoad P C s (l.add v x T) := by
  have hP := U.opt.maximal
  have hreg := hP.toRegular
  have L := S.M.L
  have h5 := S.step3 U K hB
  have hT2 := K.two hreg S.main.free
  obtain ⟨g₀, hg₀, hg₀'⟩ := K.meet
  have hnr : ¬ I.Reach P s l x v := fun hr => by
    obtain ⟨n, P', e, _, R⟩ := L.close hP U.suc hr S.act K.ne T K.sub_J K.min (fun _ hp => Choice.keeps hB hp)
      (fun z _ hz => K.gift S hreg z hz) (Or.inl K.edge) (fun hl h => absurd K.edge (hl.not_edge _ (Or.inl h))) (fun z hz _ => h5 z hz)
    obtain ⟨h, h'⟩ := R.two_goods hP U.suc 0 (by omega) K.edge hT2
    have h' : T = I.K x := h'
    obtain ⟨m, a1, a2, a3, a4⟩ := S.M.soft_end hreg x h (L.land_none hreg S.out (h' ▸ K.sub_J))
    exact L.land_run hP U.suc R (e ▸ S.act) a3 a1 a2 a4
  refine ⟨hnr, L.add S.out (Or.inr S.main.1) K.ne K.edge K.sub_J K.meet K.min (fun m hm hr => ?_) (fun h => absurd h S.main.not_small) h5
    (fun hp => ?_), S.M.ac.add S.act hnr, fun m hm => mem_insert_of_mem (S.M.sm m hm), fun m hm hs => ?_⟩
  · have := K.gift S hreg m (Or.inl hm)
    rw [gift_load hm hr] at this
    exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left this)
  · have h1 := card_pos.2 ⟨g₀, mem_inter.2 ⟨hg₀, hg₀'⟩⟩
    obtain ⟨k, hk, hk'⟩ := Choice.keeps hB hp
    have h2 : (T ∩ P v).card < (P v).card := card_lt_card ⟨inter_subset_right, fun h => hk' (mem_inter.1 (h hk)).1⟩
    rw [S.main_card hreg] at h2; omega
  · obtain ⟨m₀, a1, a2, a3⟩ := S.M.l7 m hm hs
    exact ⟨m₀, mem_insert_of_mem a1, a2, a3.lift id fun a b (h : I.Lands P l a b) => (h.add S.out (Or.inl rfl)).1⟩

/-- Step 4, second part: the agent `m` before the first modest agent `w` on the walk from `v` -/
theorem Stage.find (S : I.Stage P C s l H v) (U : I.Setup P C s) (K : I.Choice P H v Y g T x) (hB : ¬ (I.Pair P v ∧ P v ⊆ T)) :
    ∃ m, m ∈ (l.add v x T).L ∧ m ∉ l.R ∧ (m = v ∨ I.Small P m) ∧ I.Reach P s (l.add v x T) v m ∧ I.Modest P C ((l.add v x T).ex m) ∧
      I.tm P ((l.add v x T).ex m) ∈ P m ∧
      (I.Leader P ((l.add v x T).ex m) → ∀ m' ∈ (l.add v x T).L, m' ∉ l.R → m' ≠ m → ¬ I.K ((l.add v x T).ex m) ⊂ (l.add v x T).T m') ∧
      (I.Soft P m → ∃ m₀ ∈ (l.add v x T).L, ¬ I.Soft P m₀ ∧ Relation.ReflTransGen (I.Lands P (l.add v x T)) m₀ m) := by
  classical
  have hP := U.opt.maximal
  have hreg := hP.toRegular
  obtain ⟨hnr, M⟩ := S.load_v U K hB
  have hvA := S.act
  have reach₁ : ∀ m ∈ l.R, I.Reach P s (l.add v x T) m v := fun m hm => (S.reach m hm).add hvA
  have hvR : v ∉ l.R := fun h => S.out (S.M.L.rel h)
  have hvL₁ : v ∈ (l.add v x T).L := mem_insert_self _ _
  have hR₁ : (l.add v x T).R = l.R := rfl
  generalize l.add v x T = l₁ at *
  have L := M.L
  have hvl : ¬ I.Leader P v := fun h => S.main.free h.frozen
  obtain ⟨n, hact, hn⟩ := M.ac v
  have re : ∀ i, i ≤ n → I.Reach P s l₁ v ((nx s l₁)^[i] v) := fun i hi => ⟨i, fun j hj => hact j (by omega), rfl⟩
  have stp : ∀ i, (nx s l₁)^[i + 1] v = nx s l₁ ((nx s l₁)^[i] v) := fun i => Function.iterate_succ_apply' _ _ _
  have inj := walk_inj _ (I.Act P l₁) v n hact hn
  -- the walk does not come back to `v`, and it meets no released agent
  have nb : ∀ i, 0 < i → i ≤ n → ¬ I.Reach P s l₁ ((nx s l₁)^[i] v) v := fun i h0 hi h => by
    have := inj 0 i (by omega) (by omega) (WReach.antisymm (M.ac v) (re i hi) h)
    omega
  have nR : ∀ i, i ≤ n → (nx s l₁)^[i] v ∉ l.R := fun i hi h => by
    rcases i with _ | i
    exacts [hvR h, nb (i + 1) (by omega) hi (reach₁ _ h)]
  -- there is a modest agent after `v`
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => by subst h; exact hn (Or.inl hvL₁)
  have hex : ∃ i, 0 < i ∧ i ≤ n ∧ I.Modest P C ((nx s l₁)^[i] v) := by
    have hlive := L.live_nx U.suc (hact (n - 1) (by omega))
    rw [← stp, Nat.sub_add_cancel hn0] at hlive
    rcases I.kinds_c P _ hlive with h | h | h | h
    · exact absurd (Or.inr h) hn
    · exact absurd (Or.inl (M.sm _ h)) hn
    · have h1 := L.before_lazy hreg U.suc (hact (n - 1) (by omega)) (by rw [← stp, Nat.sub_add_cancel hn0]; exact h)
      refine ⟨n - 1, Nat.pos_of_ne_zero fun h0 => ?_, by omega, Or.inl h1⟩
      rw [h0] at h1; exact hvl h1
    · exact ⟨n, hn0, le_rfl, Or.inr ⟨h, fun hf => hn (Or.inl (L.full _ hf).1)⟩⟩
  obtain ⟨k, ⟨hk0, hkn, hw⟩, hkm⟩ : ∃ k, (0 < k ∧ k ≤ n ∧ I.Modest P C ((nx s l₁)^[k] v)) ∧ ∀ j < k, ¬ (0 < j ∧ j ≤ n ∧ I.Modest P C ((nx s l₁)^[j] v)) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j h => Nat.find_min hex h⟩
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  -- no agent before `w` is a leader
  have nl : ∀ j, j ≤ k → ¬ I.Leader P ((nx s l₁)^[j] v) := fun j hj h => by
    rcases j with _ | j
    exacts [hvl h, hkm (j + 1) (by omega) ⟨by omega, by omega, Or.inl h⟩]
  have hmA := hact k (by omega)
  have need : ∀ g, ¬ I.IsEdge ((nx s l₁)^[k + 1] v) (P ((nx s l₁)^[k + 1] v)) {g} := fun g h =>
    hw.elim (fun h' => h'.no_need g h) fun h' => (h'.1.facts hreg).2.1 g h
  have hmL : (nx s l₁)^[k] v ∈ l₁.L := hmA.resolve_right fun hf => by
    obtain ⟨g, hg, hg'⟩ := id hf
    refine need g ?_
    rw [stp, L.nx_frozen hf]; exact (U.suc _ g hg hg').1
  have hmw : l₁.ex ((nx s l₁)^[k] v) = (nx s l₁)^[k + 1] v := by rw [stp, nx_load hmL]
  -- `m = v` or `m` is small
  have hms : (nx s l₁)^[k] v = v ∨ I.Small P ((nx s l₁)^[k] v) := by
    rcases k with _ | k
    · exact Or.inl rfl
    right
    rcases L.kind _ hmL with h | h | h
    · exact h
    · exact absurd (L.before_lazy hreg U.suc (hact k (by omega)) (by rw [← stp]; exact h)) (nl k (by omega))
    · exfalso
      by_cases hf : I.Full P C ((nx s l₁)^[k + 1] v)
      · exact L.full_exit U.com hreg hf h (hmw ▸ hw)
      · exact hkm (k + 1) (by omega) ⟨by omega, by omega, Or.inr ⟨h, hf⟩⟩
  have hmF : ¬ I.Full P C ((nx s l₁)^[k] v) := hms.elim (fun e => by rw [e]; exact S.main.2) fun h => h.not_full U.com
  have hmR := nR k (by omega)
  have hE := L.edge _ hmL
  have hsub := L.sub _ hmL
  rw [hmw] at hE
  have dis : ∀ m' ∈ l₁.L, m' ∉ l.R → m' ≠ (nx s l₁)^[k] v → Disjoint (l₁.T ((nx s l₁)^[k] v)) (l₁.T m') := fun m' h1 h2 h3 => by
    have := L.gift_disj hreg _ m' hmA (Or.inl h1) h3.symm
    rwa [gift_load hmL (hR₁ ▸ hmR), gift_load h1 (hR₁ ▸ h2)] at this
  refine ⟨_, hmL, hmR, hms, re k (by omega), ?_⟩
  rw [hmw]
  refine ⟨hw, ?_, fun hl m' h1 h2 h3 hss => ?_, fun hs => ?_⟩
  · -- `t_w ∈ B_m`
    rcases hw with hl | ⟨hp, _⟩
    · rw [hl.tm_eq]
      obtain ⟨hb, q, hq, hqT⟩ := hl.edge_mem _ hE
      by_contra hbm
      have hbJ := (mem_union.1 (hsub hb)).resolve_left hbm
      obtain ⟨m', h1, h2, h3, h4⟩ := M.second U.opt U.com U.num U.suc _ hl
        (fun z hz hz' => nb (k + 1) (by omega) hkn (hz.trans (reach₁ z (hR₁ ▸ hz')))) hbJ q hq
        ((mem_union.1 (hsub hqT)).symm.imp id fun h => ⟨_, h, L.card2 hreg _ hmL⟩)
      have hne : m' ≠ (nx s l₁)^[k] v := fun e => by
        rw [e] at h3
        refine h3.elim hmF fun h => ?_
        rw [stp] at h
        exact (M.ac _).irr hmA h
      have := dis m' h1 (hR₁ ▸ h2) hne
      exact h4.elim (disjoint_left.1 this hb) (disjoint_left.1 this hqT)
    · rw [hp.tm_eq]
      have h1 := ((hp.facts hreg).2.2.1 _).1 hE
      exact (mem_union.1 (hsub (h1 ▸ (hp.facts hreg).2.2.2.2))).resolve_right (I.own_b P hP _ hp).1
  · obtain ⟨_, q, hq, hqT⟩ := hl.edge_mem _ hE
    exact disjoint_left.1 (dis m' h1 h2 h3) hqT (hss.1 hq)
  · -- (L7) for `m`
    have key : ∀ i, i ≤ k → I.Soft P ((nx s l₁)^[i] v) →
        ∃ m₀ ∈ l₁.L, ¬ I.Soft P m₀ ∧ Relation.ReflTransGen (I.Lands P l₁) m₀ ((nx s l₁)^[i] v) := by
      intro i
      induction i with
      | zero => exact fun _ h => absurd h S.main.not_soft
      | succ i ih =>
        intro hi hs
        have hyL : (nx s l₁)^[i] v ∈ l₁.L := (hact i (by omega)).resolve_right fun hf =>
          nl i (by omega) (L.before_low hreg U.suc hf (Or.inl (by rw [← stp]; exact hs)))
        have hland : I.Lands P l₁ ((nx s l₁)^[i] v) ((nx s l₁)^[i + 1] v) :=
          ⟨hyL, hR₁ ▸ nR i (by omega), hs, by rw [stp, nx_load hyL]⟩
        by_cases h : I.Soft P ((nx s l₁)^[i] v)
        · obtain ⟨m₀, a1, a2, a3⟩ := ih (by omega) h
          exact ⟨m₀, a1, a2, a3.tail hland⟩
        · exact ⟨_, hyL, h, .single hland⟩
    exact key k le_rfl hs

/-- Step 4, end: when a small agent `m` is released, it holds `g`, and `v` holds the rest of `Y` -/
theorem Stage.hold_small (S : I.Stage P C s l H v) (U : I.Setup P C s) (K : I.Choice P H v Y g T x) {m : A} (hmL : m ∈ l.L) (hmR : m ∉ l.R)
    (hm : I.Small P m) :
    I.Hold P C ((l.add v x T).release m) (Function.update (Function.update H v (Y.erase g)) m {g}) := by
  have hreg := U.opt.maximal.toRegular
  have L := S.M.L
  have hmv : m ≠ v := fun e => S.out (e ▸ hmL)
  set H' := Function.update (Function.update H v (Y.erase g)) m {g} with hH'
  have Hm : H' m = {g} := Function.update_self _ _ _
  have Hv : H' v = Y.erase g := by rw [hH', Function.update_of_ne hmv.symm, Function.update_self]
  have Ho : ∀ i, i ≠ m → i ≠ v → H' i = H i := fun i h1 h2 => by rw [hH', Function.update_of_ne h1, Function.update_of_ne h2]
  have hY : ∀ a ∈ Y, a ∈ J P ∧ ∀ i, a ∉ H i := fun a ha => (mem_pile P H a).1 (K.pileY ha)
  have hYd : ∀ i, i ≠ m → i ≠ v → Disjoint Y (H' i) := fun i h1 h2 => disjoint_left.2 fun a ha ha' => (hY a ha).2 i (Ho i h1 h2 ▸ ha')
  have hgY : ({g} : Finset G) ⊆ Y := singleton_subset_iff.2 K.gY
  have w : ∀ {a : A}, a ∈ insert v l.L → a ∉ insert m l.R → a ∉ l.R ∧ a ≠ m := fun {a} _ h =>
    ⟨fun h' => h (mem_insert_of_mem h'), fun e => h (mem_insert.2 (Or.inl e))⟩
  have three : ∀ i, i = m ∨ i = v ∨ (i ≠ m ∧ i ≠ v) := fun i => by tauto
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i y T' hy hE => ?_, fun i hi => ?_, fun a ha hr q hq => ?_, fun a hf => ?_, fun a ha h hr => ?_⟩
  · rcases three i with rfl | rfl | ⟨h1, h2⟩
    · rw [Hm]; exact singleton_subset_iff.2 (hY g K.gY).1
    · rw [Hv]; exact fun a ha => (hY a (mem_of_mem_erase ha)).1
    · rw [Ho i h1 h2]; exact S.hold.sub i
  · rcases three i with rfl | rfl | ⟨h1, h2⟩ <;> rcases three j with rfl | rfl | ⟨h3, h4⟩
    · exact absurd rfl hij
    · rw [Hm, Hv]; exact disjoint_singleton_left.2 (notMem_erase _ _)
    · rw [Hm]; exact disjoint_of_subset_left hgY (hYd j h3 h4)
    · rw [Hm, Hv]; exact disjoint_singleton_right.2 (notMem_erase _ _)
    · exact absurd rfl hij
    · rw [Hv]; exact disjoint_of_subset_left (erase_subset _ _) (hYd j h3 h4)
    · rw [Hm]; exact (disjoint_of_subset_left hgY (hYd i h1 h2)).symm
    · rw [Hv]; exact (disjoint_of_subset_left (erase_subset _ _) (hYd i h1 h2)).symm
    · rw [Ho i h1 h2, Ho j h3 h4]; exact S.hold.disj i j hij
  · rcases three i with rfl | rfl | ⟨h1, h2⟩
    · rw [Hm]
      refine (I.kinds_a P hreg i hm.1).2.2 _ (union_subset_union subset_rfl (singleton_subset_iff.2 (hY g K.gY).1)) ?_ y T' hE
      have := card_union_le (P i) {g}; have := hm.2; rw [card_singleton] at *; omega
    · rw [Hv]; exact K.last y T' hy hE
    · rw [Ho i h1 h2]; exact S.hold.l1 i y T' hy hE
  · have hi : i ∉ insert v l.L := hi
    rw [mem_insert, not_or] at hi
    rw [Ho i (fun e => hi.2 (e ▸ hmL)) hi.1]; exact S.hold.out i hi.2
  · obtain ⟨hr', ham⟩ := w ha hr
    by_cases hav : a = v
    · subst hav
      simp only [Ld.add, Ld.release, Function.update_self, mem_inter] at hq
      have hqY : q ∈ Y := (mem_union.1 (K.sub hq.1)).resolve_left ((mem_J P q).1 hq.2 _)
      by_cases e : q = g
      · exact ⟨m, by rw [Hm, e]; exact mem_singleton_self _⟩
      · exact ⟨a, by rw [Hv]; exact mem_erase.2 ⟨e, hqY⟩⟩
    · have haL : a ∈ l.L := (mem_insert.1 ha).resolve_left hav
      simp only [Ld.add, Ld.release, Function.update_of_ne hav] at hq
      obtain ⟨i, hi⟩ := S.hold.cov a haL hr' q hq
      refine ⟨i, ?_⟩
      rw [Ho i (fun e => ?_) (fun e => ?_)]
      · exact hi
      · rw [e, S.hold.small m hmL hm hmR] at hi
        exact disjoint_left.1 (L.cost m hmL a haL hmR hr' ham.symm) hi hq
      · rw [e, S.hold.out v S.out] at hi; simp at hi
  · have h1 : a ≠ m := fun e => hm.not_full U.com (e ▸ hf)
    have h2 : a ≠ v := fun e => S.main.2 (e ▸ hf)
    simp only [Ld.add, Ld.release, Function.update_of_ne h2]; rw [Ho a h1 h2]; exact S.hold.full a hf
  · obtain ⟨hr', ham⟩ := w ha hr
    have h2 : a ≠ v := fun e => S.main.not_small (e ▸ h)
    simp only [Ld.add, Ld.release, Function.update_of_ne h2]; rw [Ho a ham h2]
    exact S.hold.small a ((mem_insert.1 ha).resolve_left h2) h hr'

/-- **one more main agent**: there is a loading as described with one more loaded agent, and a main agent as before for it -/
theorem Stage.step (S : I.Stage P C s l H v) (U : I.Setup P C s) (hns : ¬ I.HasSplit P) :
    ∃ l' H' v', I.Stage P C s l' H' v' ∧ l'.L.card = l.L.card + 1 := by
  have hreg := U.opt.maximal.toRegular
  obtain ⟨Y, g, T, x, K⟩ := S.step1 U hns
  have hc : (insert v l.L).card = l.L.card + 1 := card_insert_of_notMem S.out
  by_cases hB : I.Pair P v ∧ P v ⊆ T
  · obtain ⟨h1, h2, h3, h4⟩ := S.step2 U K hB.1 hB.2
    obtain ⟨v', h⟩ := S.release_v U K h1 h2 h3 h4
    exact ⟨_, _, v', h, hc⟩
  · obtain ⟨m, hmL, hmR, hms, hre, hw, ht, h5, h7⟩ := S.find U K hB
    obtain ⟨hnr, M⟩ := S.load_v U K hB
    have hmF : ¬ I.Full P C m := hms.elim (fun e => by rw [e]; exact S.main.2) fun h => h.not_full U.com
    have L' := M.L.release hmL hmF hw ht h5
    have hns : ¬ I.Soft P ((l.add v x T).ex m) := fun h => hw.elim (fun h' => h.2.1 h'.frozen) fun h' => by
      have := h'.1.1; have := h.small.2; omega
    have hln : ∀ a b, I.Lands P (l.add v x T) a b → I.Lands P ((l.add v x T).release m) a b := fun a b h =>
      ⟨h.1, fun h' => (mem_insert.1 h').elim (fun e => hns (by rw [← e, h.2.2.2]; exact h.2.2.1)) h.2.1, h.2.2⟩
    have M' : I.MLoad P C s ((l.add v x T).release m) := by
      refine ⟨L', M.ac, M.sm, fun z hz hs => ?_⟩
      obtain ⟨m₀, a1, a2, a3⟩ : ∃ m₀ ∈ (l.add v x T).L, ¬ I.Soft P m₀ ∧ Relation.ReflTransGen (I.Lands P (l.add v x T)) m₀ z := by
        rcases mem_insert.1 hz with rfl | hz
        exacts [h7 hs, M.l7 z hz hs]
      exact ⟨m₀, a1, a2, a3.lift id hln⟩
    have hr : ∀ z ∈ ((l.add v x T).release m).R, I.Reach P s ((l.add v x T).release m) z v ∨ I.Reach P s ((l.add v x T).release m) v z := fun z hz => by
      rcases mem_insert.1 hz with rfl | hz
      exacts [Or.inr hre, Or.inl ((S.reach z hz).add (x := x) (T := T) S.act)]
    by_cases hmv : m = v
    · subst hmv
      obtain ⟨v', h⟩ := next_stage M' S.hold_release U.suc (mem_insert_self _ _) hr
      exact ⟨_, _, v', h, hc⟩
    · obtain ⟨v', h⟩ := next_stage M' (S.hold_small U K ((mem_insert.1 hmL).resolve_left hmv) hmR (hms.resolve_left hmv)) U.suc (mem_insert_self _ _) hr
      exact ⟨_, _, v', h, hc⟩

/-- **a regular state with the largest key has a split** -/
theorem optimal_split (I : Core A G) [Nonempty A] (P : State A G) (hO : I.Optimal P) : I.HasSplit P := by
  classical
  by_contra hns
  obtain ⟨C, hC, hg⟩ := I.exists_csys P
  obtain ⟨s, hs⟩ := I.exists_succ P
  have U : I.Setup P C s := ⟨hO, hC, hg, hs⟩
  obtain ⟨l, H, L, hH, ac, hR, hL⟩ := small_load hO hns hC hg hs
  have M : I.MLoad P C s l := ⟨L, ac, fun m h => (hL m).2 (Or.inr h), fun m h => by rw [hR] at h; simp at h⟩
  by_cases hm : ∃ v, I.Main P C v
  · obtain ⟨v, hv⟩ := hm
    have S : I.Stage P C s l H v := ⟨M, hH, hv, fun h => ((hL v).1 h).elim hv.2 hv.not_small, fun m h => by rw [hR] at h; simp at h⟩
    have key : ∀ n, ∃ l H v, I.Stage P C s l H v ∧ n ≤ l.L.card := fun n => by
      induction n with
      | zero => exact ⟨l, H, v, S, Nat.zero_le _⟩
      | succ n ih =>
        obtain ⟨l, H, v, S, h⟩ := ih
        obtain ⟨l', H', v', S', h'⟩ := S.step U hns
        exact ⟨l', H', v', S', by omega⟩
    obtain ⟨l, _, _, _, h⟩ := key (Fintype.card A + 1)
    have := card_le_univ l.L; omega
  · by_cases hx : ∃ x, I.Act P l x
    · obtain ⟨x, hx⟩ := hx
      obtain ⟨v', _, _, h⟩ := L.end_main hs ac M.sm x hx
      exact hm ⟨v', h⟩
    · push Not at hx
      have hno : ∀ x T, ¬ I.IsEdge x (P x) T := fun x T hE => by
        rcases I.kinds_c P x (I.live_of_edge P x T hE) with h | h | h
        · exact hx x (Or.inr h)
        · exact hx x (Or.inl (M.sm x h))
        · by_cases hf : I.Full P C x
          exacts [hx x (Or.inl (L.full x hf).1), hm ⟨x, h, hf⟩]
      have h1 : ∀ q, ∃ i, ∀ j, q ∈ P j → i = j := fun q => by
        by_cases h : ∃ i, q ∈ P i
        · obtain ⟨i, hi⟩ := h; exact ⟨i, fun j hj => I.unique_holder P hO.reg.valid.toIsState hi hj⟩
        · push Not at h; exact ⟨Classical.arbitrary A, fun j hj => absurd hj (h j)⟩
      choose X hX using h1
      exact hns ⟨X, fun i q hq => hX q i hq, fun i j T _ hE => absurd hE (hno j T)⟩

end Core
end EFX.K4
