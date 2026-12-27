import Lean4k.Loading.Landing
/-! # Loading: how a loading changes when an agent is loaded or released, and how a commit system grows -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]

namespace Core

/-- `v` is loaded with the exit `x` and the edge `T`, as the last agent in the order -/
def Ld.add (l : Ld A G) (v x : A) (T : Finset G) : Ld A G :=
  ⟨insert v l.L, l.R, Function.update l.ex v x, Function.update l.T v T, Function.update l.rk v (l.L.sup l.rk + 1)⟩
/-- `m` is released -/
def Ld.release (l : Ld A G) (m : A) : Ld A G := ⟨l.L, insert m l.R, l.ex, l.T, l.rk⟩

variable {I : Core A G} {P : State A G} {C : A → Option (A × G)} {s : A → A} {l : Ld A G}

theorem Main.not_small {v : A} (h : I.Main P C v) : ¬ I.Small P v := fun h' => by
  have := h'.2
  rcases h.1 with h | h
  · have := h.card; omega
  · have := h.1; omega

theorem Small.not_full (hC : I.CSys P C) {m : A} (h : I.Small P m) : ¬ I.Full P C m := fun h' => by
  have := h.2
  rcases h'.kind hC with h | h
  · have := h.card; omega
  · have := h.1; omega

/-- loading one more agent -/
theorem Load.add (L : I.Load P C l) {v x : A} {T : Finset G} (hv : v ∉ l.L) (kind : I.Small P v ∨ I.Lazy P v ∨ I.Pair P v) (ne : x ≠ v)
    (edge : I.IsEdge x (P x) T) (sub : T ⊆ P v ∪ J P) (meet : ∃ g ∈ T, g ∈ P v) (min : ∀ y T', y ≠ v → I.IsEdge y (P y) T' → ¬ T' ⊂ T)
    (cost : ∀ m ∈ l.L, m ∉ l.R → Disjoint (T ∩ J P) (l.T m ∩ J P)) (small : I.Small P v → P v ⊆ T ∧ (I.Soft P x → x ∈ l.L))
    (l5 : ∀ m ∈ l.R, I.Leader P (l.ex m) → ¬ I.K (l.ex m) ⊂ T) (l6 : I.Pair P v → (T ∩ P v).card = 1) : I.Load P C (l.add v x T) := by
  have hF : ¬ I.Full P C v := fun h => hv (L.full v h).1
  have e1 : ∀ m ∈ l.L, Function.update l.ex v x m = l.ex m := fun m hm => Function.update_of_ne (fun e => hv (by rwa [e] at hm)) _ _
  have e2 : ∀ m ∈ l.L, Function.update l.T v T m = l.T m := fun m hm => Function.update_of_ne (fun e => hv (by rwa [e] at hm)) _ _
  have e3 : ∀ m ∈ l.L, Function.update l.rk v (l.L.sup l.rk + 1) m = l.rk m := fun m hm => Function.update_of_ne (fun e => hv (by rwa [e] at hm)) _ _
  have all : ∀ p : A → Prop, p v → (∀ m ∈ l.L, p m) → ∀ m ∈ insert v l.L, p m := fun p h1 h2 m hm => by
    rcases mem_insert.1 hm with rfl | hm
    exacts [h1, h2 m hm]
  refine ⟨all _ kind L.kind, L.rel.trans (subset_insert _ _), ?_, ?_, ?_, ?_, ?_, ?_, fun m hm => ?_, ?_, fun m hm => ?_, ?_⟩ <;> simp only [Ld.add]
  · exact all _ (by simpa using ne) fun m hm => by rw [e1 m hm]; exact L.ne m hm
  · exact all _ (by simpa using edge) fun m hm => by rw [e1 m hm, e2 m hm]; exact L.edge m hm
  · exact all _ (by simpa using sub) fun m hm => by rw [e2 m hm]; exact L.sub m hm
  · exact all _ (by simpa using meet) fun m hm => by rw [e2 m hm]; exact L.meet m hm
  · exact all _ (by simpa using min) fun m hm => by rw [e2 m hm]; exact L.min m hm
  · refine all _ (all _ (fun _ _ h => absurd rfl h) fun m hm _ h2 _ => ?_) fun m hm => all _ (fun h1 _ _ => ?_) fun m' hm' => ?_
    · rw [Function.update_self, e2 m hm]; exact cost m hm h2
    · rw [Function.update_self, e2 m hm]; exact (cost m hm h1).symm
    · rw [e2 m hm, e2 m' hm']; exact L.cost m hm m' hm'
  · have h := L.full m hm
    rw [e1 m h.1, e2 m h.1]; exact ⟨mem_insert_of_mem h.1, h.2⟩
  · refine all _ (fun h _ => ?_) fun m hm h1 h2 => ?_
    · rw [Function.update_self, Function.update_self, Function.update_self]
      refine ⟨(small h).1, fun h' => ⟨mem_insert_of_mem ((small h).2 h'), ?_⟩⟩
      rw [e3 x ((small h).2 h')]; exact Nat.lt_succ_of_le (le_sup (f := l.rk) ((small h).2 h'))
    · rw [e1 m hm, e2 m hm, e3 m hm]
      have := L.small m hm h1 h2
      exact ⟨this.1, fun h => ⟨mem_insert_of_mem (this.2 h).1, by rw [e3 _ (this.2 h).1]; exact (this.2 h).2⟩⟩
  · have h := L.rels m hm
    rw [e1 m (L.rel hm)]
    refine ⟨h.1, h.2.1, fun hl => all _ (fun _ => ?_) fun m' hm' => ?_⟩
    · rw [Function.update_self]; exact l5 m hm hl
    · rw [e2 m' hm']; exact h.2.2 hl m' hm'
  · exact all _ (fun _ h _ => by rw [Function.update_self]; exact l6 h) fun m hm => by rw [e2 m hm]; exact L.pair m hm

/-- releasing a loaded agent -/
theorem Load.release (L : I.Load P C l) {m : A} (hm : m ∈ l.L) (hF : ¬ I.Full P C m) (h1 : I.Modest P C (l.ex m)) (h2 : I.tm P (l.ex m) ∈ P m)
    (h3 : I.Leader P (l.ex m) → ∀ m' ∈ l.L, m' ∉ l.R → m' ≠ m → ¬ I.K (l.ex m) ⊂ l.T m') : I.Load P C (l.release m) := by
  have w : ∀ {m'}, m' ∉ insert m l.R → m' ∉ l.R ∧ m' ≠ m := fun h => ⟨fun h' => h (mem_insert_of_mem h'), fun h' => h (h' ▸ mem_insert_self _ _)⟩
  refine ⟨L.kind, insert_subset hm L.rel, L.ne, L.edge, L.sub, L.meet, L.min, fun a ha b hb h h' => L.cost a ha b hb (w h).1 (w h').1,
    fun a ha => ?_, fun a ha h h' => L.small a ha h (w h').1, fun a ha => ?_, fun a ha h h' h'' => L.pair a ha h h' (w h'').1⟩
  · have h := L.full a ha
    refine ⟨h.1, fun h' => ?_, h.2.2⟩
    rcases mem_insert.1 h' with rfl | h'
    exacts [hF ha, h.2.1 h']
  · rcases mem_insert.1 ha with rfl | ha
    · exact ⟨h1, h2, fun hl m' hm' h' => h3 hl m' hm' (w h').1 (w h').2⟩
    · exact ⟨(L.rels a ha).1, (L.rels a ha).2.1, fun hl m' hm' h' => (L.rels a ha).2.2 hl m' hm' (w h').1⟩

/-- loading an agent and releasing it at once -/
theorem Load.add_release (L : I.Load P C l) {v x : A} {T : Finset G} (hv : v ∉ l.L) (kind : I.Lazy P v ∨ I.Pair P v) (ne : x ≠ v)
    (edge : I.IsEdge x (P x) T) (sub : T ⊆ P v ∪ J P) (meet : ∃ g ∈ T, g ∈ P v) (min : ∀ y T', y ≠ v → I.IsEdge y (P y) T' → ¬ T' ⊂ T)
    (h1 : I.Modest P C x) (h2 : I.tm P x ∈ P v) (h3 : I.Leader P x → ∀ m ∈ l.L, m ∉ l.R → ¬ I.K x ⊂ l.T m) :
    I.Load P C ((l.add v x T).release v) := by
  have hF : ¬ I.Full P C v := fun h => hv (L.full v h).1
  have e1 : ∀ m ∈ l.L, Function.update l.ex v x m = l.ex m := fun m hm => Function.update_of_ne (fun e => hv (by rwa [e] at hm)) _ _
  have e2 : ∀ m ∈ l.L, Function.update l.T v T m = l.T m := fun m hm => Function.update_of_ne (fun e => hv (by rwa [e] at hm)) _ _
  have e3 : ∀ m ∈ l.L, Function.update l.rk v (l.L.sup l.rk + 1) m = l.rk m := fun m hm => Function.update_of_ne (fun e => hv (by rwa [e] at hm)) _ _
  have all : ∀ p : A → Prop, p v → (∀ m ∈ l.L, p m) → ∀ m ∈ insert v l.L, p m := fun p h1 h2 m hm => by
    rcases mem_insert.1 hm with rfl | hm
    exacts [h1, h2 m hm]
  have w : ∀ {m}, m ∈ insert v l.L → m ∉ insert v l.R → m ∈ l.L ∧ m ∉ l.R := fun h h' =>
    ⟨(mem_insert.1 h).resolve_left fun e => h' (e ▸ mem_insert_self _ _), fun h'' => h' (mem_insert_of_mem h'')⟩
  refine ⟨all _ (Or.inr kind) L.kind, insert_subset_insert _ L.rel, ?_, ?_, ?_, ?_, ?_, fun m hm m' hm' h h' => ?_, fun m hm => ?_,
    fun m hm h h' => ?_, fun m hm => ?_, fun m hm h h' h'' => ?_⟩ <;> simp only [Ld.add, Ld.release] at *
  · exact all _ (by simpa using ne) fun m hm => by rw [e1 m hm]; exact L.ne m hm
  · exact all _ (by simpa using edge) fun m hm => by rw [e1 m hm, e2 m hm]; exact L.edge m hm
  · exact all _ (by simpa using sub) fun m hm => by rw [e2 m hm]; exact L.sub m hm
  · exact all _ (by simpa using meet) fun m hm => by rw [e2 m hm]; exact L.meet m hm
  · exact all _ (by simpa using min) fun m hm => by rw [e2 m hm]; exact L.min m hm
  · rw [e2 m (w hm h).1, e2 m' (w hm' h').1]; exact L.cost m (w hm h).1 m' (w hm' h').1 (w hm h).2 (w hm' h').2
  · have h := L.full m hm
    rw [e1 m h.1, e2 m h.1]
    refine ⟨mem_insert_of_mem h.1, fun h' => ?_, h.2.2⟩
    rcases mem_insert.1 h' with rfl | h'
    exacts [hF hm, h.2.1 h']
  · obtain ⟨a, b⟩ := w hm h'
    rw [e1 m a, e2 m a, e3 m a]
    have := L.small m a h b
    exact ⟨this.1, fun h => ⟨mem_insert_of_mem (this.2 h).1, by rw [e3 _ (this.2 h).1]; exact (this.2 h).2⟩⟩
  · rcases mem_insert.1 hm with rfl | hm
    · rw [Function.update_self]
      exact ⟨h1, h2, fun hl m' hm' h' => by rw [e2 m' (w hm' h').1]; exact h3 hl m' (w hm' h').1 (w hm' h').2⟩
    · have h := L.rels m hm
      rw [e1 m (L.rel hm)]
      exact ⟨h.1, h.2.1, fun hl m' hm' h' => by rw [e2 m' (w hm' h').1]; exact h.2.2 hl m' (w hm' h').1 (w hm' h').2⟩
  · obtain ⟨a, b⟩ := w hm h''
    rw [e2 m a]; exact L.pair m a h h' b

/-- the walks after `v` was loaded -/
theorem add_agree {v x : A} {T : Finset G} (y : A) (hy : y ≠ v) :
    nx s (l.add v x T) y = nx s l y ∧ (I.Act P (l.add v x T) y ↔ I.Act P l y) := by
  constructor
  · unfold nx; simp only [Ld.add, mem_insert, hy, false_or, Function.update_of_ne hy]
  · unfold Act; simp only [Ld.add, mem_insert, hy, false_or]

theorem Reach.add {v x : A} {T : Finset G} (hv : ¬ I.Act P l v) {y z : A} (h : I.Reach P s l y z) : I.Reach P s (l.add v x T) y z :=
  h.mono hv fun y hy => I.add_agree y hy

/-- if the exit of the new agent `v` does not reach `v`, then no walk returns -/
theorem Acyc.add {v x : A} {T : Finset G} (ac : I.Acyc P s l) (hv : ¬ I.Act P l v) (hx : ¬ I.Reach P s l x v) : I.Acyc P s (l.add v x T) :=
  WStops.add ac hv (fun y hy => add_agree y hy) (Or.inl (mem_insert_self _ _)) (by
    have : nx s (l.add v x T) v = x := by unfold nx; simp [Ld.add]
    rw [this]; exact hx)

/-- goods of `B_v` and of the pile are not in gifts if `v` is not loaded -/
theorem Load.pile_gift {H : A → Finset G} (L : I.Load P C l) (hP : I.Regular P) (hH : I.Hold P C l H) {v : A} (hv : ¬ I.Act P l v) {B : Finset G}
    (hB : B ⊆ P v ∪ pile P H) (z : A) (hz : I.Act P l z) : Disjoint B (I.gift P l z) := disjoint_left.2 fun g hg hg' => by
  rcases L.gift_sub z hz g hg' with h1 | ⟨h1, h2, h3, h4⟩ <;> rcases mem_union.1 (hB hg) with h | h
  · exact hv (I.unique_holder P hP.valid.toIsState h h1 ▸ hz)
  · exact (mem_J P g).1 ((mem_pile P H g).1 h).1 _ h1
  · exact (mem_J P g).1 h1 _ h
  · obtain ⟨i, hi⟩ := hH.cov z h2 h3 g (mem_inter.2 ⟨h4, h1⟩)
    exact ((mem_pile P H g).1 h).2 i hi

/-- the good of a commit in `C` is held -/
theorem commit_held {H : A → Finset G} (L : I.Load P C l) (hC : I.CSys P C) (hH : I.Hold P C l H) {m x : A} {e : G} (h : C m = some (x, e)) :
    e ∉ pile P H := fun he => by
  have hf := L.full m (.com m (by rw [h]; simp))
  obtain ⟨i, hi⟩ := hH.cov m hf.1 hf.2.1 e (mem_inter.2 ⟨by rw [(hf.2.2.1 x e h).2]; exact mem_insert_self _ _, (hC.com m x e h).2.1⟩)
  exact ((mem_pile P H e).1 he).2 i hi

/-- one more commit -/
theorem CSys.add (hC : I.CSys P C) {m x : A} {e : G} (h : I.IsCommit P m x e) (he : ∀ m' x' e', C m' = some (x', e') → e' ≠ e) :
    I.CSys P (Function.update C m (some (x, e))) := by
  refine ⟨fun m' x' e' h' => ?_, fun m₁ m₂ x₁ x₂ e₁ e₂ hne h1 h2 => ?_⟩
  · by_cases hm : m' = m
    · subst hm; rw [Function.update_self] at h'; cases h'; exact h
    · rw [Function.update_of_ne hm] at h'; exact hC.com m' x' e' h'
  · by_cases a : m₁ = m
    · subst a; rw [Function.update_self] at h1; cases h1
      rw [Function.update_of_ne hne.symm] at h2; exact (he _ _ _ h2).symm
    · rw [Function.update_of_ne a] at h1
      by_cases b : m₂ = m
      · subst b; rw [Function.update_self] at h2; cases h2; exact he _ _ _ h1
      · rw [Function.update_of_ne b] at h2; exact hC.inj _ _ _ _ _ _ hne h1 h2

theorem nC_add (C : A → Option (A × G)) (m : A) (p : A × G) (h : C m = none) : nC (Function.update C m (some p)) = nC C + 1 := by
  unfold nC
  rw [← card_insert_of_notMem (s := univ.filter fun m => (C m).isSome) (a := m) (by simp [h])]
  congr 1; ext x
  simp only [mem_filter, mem_univ, true_and, mem_insert]
  by_cases hx : x = m
  · subst hx; simp
  · simp [hx]

end Core
end EFX.K4
