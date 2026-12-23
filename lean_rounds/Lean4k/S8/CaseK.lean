import Lean4k.S8.Load
import Lean4k.S6.MoreCommits
import Lean4k.Helpers.w06.CaseKRun
/-! # ALGO_TARGET4 7.3 -/
set_option autoImplicit false
open Finset
namespace EFX.K4
variable {A G : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
namespace Core
variable (I : Core A G)

/-- **7.3**: an option of the main `v` does not strictly contain `K_f` for an agent `f` that falls on the path. Otherwise take the last such node `p` on
the path, let the path from `p` to `v` be carried out, let `v` give `K_f` to `f`, and let `p` get the top of `f`. Then the edge is a commit of `f`. -/
theorem caseK (P : State A G) (C : A → Option A) (hO : I.Optimal P C) (F : I.Frame P C) (L : Ld A G) (h : L.Ok I F) (ha : L.Acyc I F)
    (v : A) (hv : I.Lazy P v) (hs : L.σ v = none) (hr : ∀ l ∈ L.Ch, L.Reach I F l v) (α : Arc A G) (hα : I.IsOption P v α)
    (hD : α.D ⊆ I.GJ P C) (hd : ∀ m, Disjoint α.D (L.cost m)) (l : A) (hl : l ∈ L.Ch) (β : Arc A G) (hβ : L.σ l = some β) (hz₀ : I.ZU P β.x) : ¬ I.K β.x ⊂ α.T := by
  classical
  intro hK₀
  have hP : I.Max2 P := Optimal.max2 I hO
  have hC := hO.csys
  have hvU : I.InU P v := Or.inr hv
  -- the last such agent on the walk to `v`
  obtain ⟨l, ⟨hl, β, hβ, hf, hK⟩, hlast⟩ : ∃ l, (l ∈ L.Ch ∧ ∃ β, L.σ l = some β ∧ I.ZU P β.x ∧ I.K β.x ⊂ α.T) ∧
      ∀ l', (l' ∈ L.Ch ∧ ∃ β, L.σ l' = some β ∧ I.ZU P β.x ∧ I.K β.x ⊂ α.T) → ¬ Relation.TransGen (L.Nx I F) l l' := by
    have : Std.Irrefl fun x y => Relation.TransGen (L.Nx I F) y x := ⟨ha⟩
    have : IsTrans A fun x y => Relation.TransGen (L.Nx I F) y x := ⟨fun _ _ _ h h' => h'.trans h⟩
    have wf : WellFounded fun x y => Relation.TransGen (L.Nx I F) y x := Finite.wellFounded_of_trans_of_irrefl _
    obtain ⟨m, hm, hm'⟩ := wf.has_min {l | l ∈ L.Ch ∧ ∃ β, L.σ l = some β ∧ I.ZU P β.x ∧ I.K β.x ⊂ α.T} ⟨l, hl, β, hβ, hz₀, hK₀⟩
    exact ⟨m, hm, fun l' hl' => hm' l' hl'⟩
  clear hK₀ hz₀
  have hnH : ∀ y, I.ZU P y → ¬ I.InH P y := fun y hz hH => (I.zt_facts' P y hz.1).2.1 (I.inH_InQ P y hH)
  obtain ⟨β', e, hβo, ⟨-, hbJ⟩ | ⟨h', -⟩⟩ := h.ch l hl
  swap
  · rw [hβ] at e; cases e; exact absurd h'.1 (hnH _ hf)
  rw [hβ] at e; cases e
  have hlh := h.host l β hβ
  have hlf : L.Nx I F l β.x := Or.inl ⟨β, hβ, rfl⟩
  have hlv : l ≠ v := by rintro rfl; rw [hs] at hβ; cases hβ
  have hfv : L.Reach I F β.x v := by
    rcases Relation.ReflTransGen.cases_head (hr l hl) with e | ⟨z, hz, hz'⟩
    · exact absurd e hlv
    · rw [Ld.nx_fun I hlf hz]; exact hz'
  have hbz : I.b β.x ∈ I.zone P l := by
    rcases mem_union.1 (I.option_sub P hP l hlh β hβo (I.option_zu P hP l hlh β hβo hf).1) with h' | h'
    · exact h'
    · rw [hβo.2.1] at h'; exact absurd (mem_inter.1 h').2 hbJ
  generalize β.x = f at *
  have hKc := I.K_card f hf.1.1.1
  have hT3 : 3 ≤ α.T.card := by have := card_lt_card hK; omega
  have hp : α.path = [] ∧ I.Claim P (I.cend P v) α.x α.T := hα.2.2.resolve_right fun ⟨q, _, _, _, _, k, _, g, _, e⟩ => by
    have := card_le_two (a := k) (b := g); rw [← e] at this; omega
  obtain ⟨hp, hcl⟩ := hp
  obtain ⟨P', hTT, hPhi, hSig, hC', hq, hPf, hgv, hcs⟩ := I.caseK_run hP hC h ha v f hv hs hf hfv α hα hp hK hD hd
  have hP' := I.max2_of_eq hP P' hTT hPhi hSig
  have hvf : v ≠ f := fun e => (I.zt_facts' P f hf.1).1 (e ▸ hvU)
  have hvQ := I.host_not_Q0 P v (Or.inr hvU)
  -- the other agents of the cycle use no good of the zone of `v`, and none of `α.D`
  have nov : ∀ y m g, y ≠ v → L.Nx I F y m → g ∈ I.zone P v ∨ g ∈ α.D → g ∉ L.gv I P y := by
    intro y m g hy hn hg hg'
    have hDJ : g ∈ α.D → g ∈ J P := fun h' => by rw [hα.2.1] at h'; exact (mem_inter.1 h').2
    rcases mem_union.1 (Ld.gv_sub I hP h hn hg') with h1 | h1 <;> rcases hg with hg | hg
    · exact hy (I.zone_owner P hP y v (Ld.not_Q0 I hP h hn) hvQ g h1 hg)
    · exact disjoint_left.1 (I.zone_disj_J P y) h1 (hDJ hg)
    · exact disjoint_left.1 (I.zone_disj_J P v) hg (Ld.cost_J I hP h y h1)
    · exact disjoint_left.1 (hd y) hg h1
  have hTz : ∀ g ∈ α.T, g ∈ I.zone P v ∨ g ∈ α.D := fun g hg => mem_union.1 (I.option_sub P hP v (Or.inr hvU) α hα hg)
  -- `v` gets the good of the agent before it
  obtain ⟨y₁, hy₁, hy₁v, hPv⟩ : ∃ y, y ≠ v ∧ L.Nx I F y v ∧ P' v = L.gv I P y := by
    rcases Relation.ReflTransGen.cases_tail hfv with e | ⟨y, hy, hyv⟩
    · exact absurd e hvf
    · have : y ≠ v := by rintro rfl; exact ha _ (.single hyv)
      exact ⟨y, this, hyv, hgv y v this hy (.single hyv) hyv⟩
  have hPv' : ∀ g ∈ P v, g ∉ P' v := fun g hg => by
    rw [hPv]; exact nov y₁ v g hy₁ hy₁v (Or.inl (I.base_zone P v hg))
  -- `v` has no chain
  have hev : I.cend P v = v := by
    by_contra hne
    have heQ := (I.cend_eq_or P hP v).resolve_left hne
    rcases Relation.ReflTransGen.cases_head (I.chainEnd_cend P hP v).1 with e | ⟨z, hz, _⟩
    · exact hne e.symm
    obtain ⟨hz1, hz2⟩ := I.nextC_some P v z hz
    have hzQ := hz1.2.1.1
    have hzP := hq.unmoved_Q I hP z hzQ
    have hE : I.Hard P' z (P v) := by
      refine ⟨?_, fun h' => I.inU_not_Q P' z (Or.inl h'.1) ((hq.Q I hP z).1 hzQ)⟩
      rw [hzP, ← hz2]; exact (I.tab_edge _ _ _ hzQ).2 rfl
    obtain ⟨j, hj, hj'⟩ := I.lemma4_3 P' hP' z (P v) hE fun g hg => (mem_J P' g).2 fun m hm => by
      by_cases hmv : m = v
      · exact hPv' g hg (hmv ▸ hm)
      rcases hcs m with e | e | ⟨y, a1, _, _, a4, a5⟩
      · rw [e] at hm; exact hmv (I.unique_holder P hP.valid.toIsState hm hg)
      · rw [e, hPf] at hm
        rcases mem_union.1 (hcl.2.2.1 (hK.1 hm)) with h' | h'
        · exact hne (I.unique_holder P hP.valid.toIsState h' hg)
        · exact (mem_J P g).1 h' v hg
      · rw [a5] at hm; exact nov y m g a1 a4 (Or.inl (I.base_zone P v hg)) hm
    have := card_lt_card hj'
    rw [I.K_card j hj.1.1, hv.2, I.K_card v hv.1.1] at this; omega
  rw [hev] at hcl
  obtain ⟨hxv, hxH, hTv, hTc⟩ := hcl
  obtain ⟨hxL, hxP, hxT⟩ := I.edge_three α.x _ _ (hP.adm _) hxH.1 hT3
  have hTJ : ∀ g ∈ α.T, g ∈ P v ∨ g ∈ J P := fun g hg => mem_union.1 (hTv hg)
  -- the exit is not `f`, and it does not move
  have hxf : α.x ≠ f := fun e => by
    have hb : I.b f ∈ α.T := by rw [hxT, e]; simp [T3]
    rcases hTJ _ hb with h' | h'
    · exact hlv (I.zone_owner P hP l v (Ld.not_Q0 I hP h hlf) hvQ _ hbz (I.base_zone P v h'))
    · exact disjoint_left.1 (I.zone_disj_J P l) hbz h'
  have hxP' : P' α.x = P α.x := by
    rcases hcs α.x with e | e | ⟨y, a1, _, _, a4, a5⟩
    · exact e
    · exact absurd e hxf
    · exfalso
      have hno : ∀ g ∈ α.T, g ∉ L.gv I P y := fun g hg => nov y _ g a1 a4 (hTz g hg)
      rcases One.gets3 I hP (Ld.one I hP h a4) with h' | ⟨h', _⟩ | ⟨_, h' | h'⟩ | ⟨h', _⟩
      · have h2 := h'.1
        rw [hxP, I.edge_a_light _ hxL, ← hxT] at h2
        obtain ⟨g, hg⟩ := I.edge_nonempty _ _ _ hxH.1
        exact hno g hg (h2 ▸ hg)
      · exact I.ne_ab _ (singleton_injective (hxP.symm.trans h'.2.2))
      · exact hno (I.b α.x) (by rw [hxT]; simp [T3]) (by rw [h']; simp)
      · exact hno (I.c α.x) (by rw [hxT]; simp [T3]) (by rw [h']; simp [K])
      · have := I.inQ_card P _ (I.inH_InQ P _ h'); rw [hxP] at this; simp at this
  have hsub : α.T ⊆ P' f ∪ J P' := fun g hg => by
    by_cases hgK : g ∈ I.K f
    · exact mem_union_left _ (hPf ▸ hgK)
    refine mem_union_right _ ((mem_J P' g).2 fun m hm => ?_)
    rcases hcs m with e | e | ⟨y, a1, _, _, a4, a5⟩
    · rw [e] at hm
      rcases hTJ g hg with h' | h'
      · have : m = v := I.unique_holder P hP.valid.toIsState hm h'
        subst this; exact hPv' g h' (e ▸ hm)
      · exact (mem_J P g).1 h' m hm
    · rw [e, hPf] at hm; exact hgK hm
    · rw [a5] at hm; exact nov y m g a1 a4 (hTz g hg) hm
  have hfF : I.Free P' f := I.free_of_card P' f (by rw [hPf, hKc])
  -- no edge of another agent lies strictly inside
  have key : ∀ y T', y ≠ f → I.IsEdge y (P' y) T' → ¬ T' ⊂ α.T := by
    intro y T' hyf hE hss
    have h2 : 2 ≤ T'.card := by
      by_contra hc
      have h0 := card_pos.2 (I.edge_nonempty _ _ _ hE)
      obtain ⟨g, rfl⟩ := card_eq_one.1 (by omega : T'.card = 1)
      exact I.not_needed P' hTT.valid f hfF g (hsub (hss.1 (mem_singleton_self g))) ⟨y, hE⟩
    by_cases hyP : P' y = P y
    · rw [hyP] at hE
      refine hTc y T' (fun e => ?_) hE hss
      subst e
      obtain ⟨g, hg⟩ := card_pos.1 (by rw [hv.2, I.K_card _ hv.1.1]; omega : 0 < (P y).card)
      exact hPv' g hg (hyP ▸ hg)
    obtain ⟨y₀, a1, a2, _, a4, a5⟩ := ((hcs y).resolve_left hyP).resolve_left hyf
    have hsingle : ∀ g, T' = {g} → False := fun g e => by rw [e] at h2; simp at h2
    have hKn : I.Mild y → P' y ≠ I.K y := fun hm e => by
      rw [e, I.edge_lazy y hm] at hE; exact hsingle _ hE
    rcases hq.mv y hyP with ⟨hyU, _⟩ | ⟨hyZ, h' | h'⟩
    · have hyf' := I.inU_facts P y hyU
      rcases One.gets3 I hP (Ld.one I hP h a4) with h' | ⟨_, h'⟩ | ⟨h', _⟩ | ⟨h', _⟩
      · have ea : P' y = {I.a y} := a5.trans ((hyf'.2.2.2.2 _).1 h')
        rw [ea] at hE
        obtain ⟨b1, k, hk⟩ := I.edge_mild_a y T' hyf'.1 hE h2
        obtain ⟨g, hg, hg'⟩ : ∃ g ∈ T', g ∈ P y := by
          rcases hyU with hu | hu
          · exact ⟨_, b1, by rw [hu.2.2]; simp⟩
          · exact ⟨k, (mem_inter.1 hk).1, by rw [hu.2]; exact (mem_inter.1 hk).2⟩
        have hyv : y = v := by
          rcases hTJ g (hss.1 hg) with h3 | h3
          · exact I.unique_holder P hP.valid.toIsState hg' h3
          · exact absurd hg' ((mem_J P g).1 h3 y)
        subst hyv
        have hA : I.Adm y {I.a y} := Or.inr (Or.inl ⟨_, I.aR y, rfl⟩)
        have p1 := I.P2 y _ _ hA hE fun hk => I.ne_ab y (singleton_injective hk.2.1)
        have p2 := (I.phi_mild y hyf'.1).1
        obtain ⟨z, T'', c1, c2, c3⟩ := I.lemma4_1 P hP y hyf'.2.1 T' (hss.1.trans hTv) (I.edge_adm y _ _ hA hE)
          (by rw [hyf'.2.2.2.1]; omega)
        exact hTc z T'' c1 c2 (c3.trans hss)
      · exact hKn hyf'.1 (a5.trans h')
      · exact (I.zt_facts' P y h'.1).1 hyU
      · exact I.inU_not_Q P y hyU (I.inH_InQ P y h')
    · -- a later agent that falls, against the choice of `l`
      have hKe : T' = I.K y := by
        rw [h'] at hE
        rcases (I.edge_b y hyZ.1.1.1 _).1 hE with e | e
        · exact absurd e (fun e => hsingle _ e)
        · exact e.1
      obtain ⟨d1, γ, d2, d3, _⟩ := Ld.gv_b I hP h a4 hyZ (a5.symm.trans h')
      exact hlast y₀ ⟨d1, γ, d2, d3 ▸ hyZ, by rw [d3, ← hKe]; exact hss⟩ (Relation.TransGen.head' hlf a2)
    · exact hKn hyZ.1.1 h'
  have hfe : I.cend P' f = f := by
    rcases Relation.ReflTransGen.cases_head (I.chainEnd_cend P' hP' f).1 with e | ⟨c, hc, _⟩
    · exact e.symm
    · obtain ⟨h1, h2⟩ := I.nextC_some P' f c hc
      refine absurd hK (key c _ h1.2.2.1 ?_)
      rw [← hPf, ← h2]; exact (I.tab_edge _ _ _ h1.2.1.1).2 rfl
  have hcom : I.IsCommit P' f α.x := by
    refine ⟨⟨hf.1.1, hPf⟩, ?_, by rw [hfe, hPf, ← hxT]; exact hK⟩
    rw [hfe, ← hxT]
    refine ⟨hxf, ⟨by rw [hxP']; exact hxH.1, fun h' => ?_⟩, hsub, key⟩
    have := I.K_card _ h'.1.1.1; rw [← h'.2] at this; omega
  have hCf : C f = none := by
    by_contra hne
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hne
    exact (I.zt_facts' P f hf.1).1 (Or.inr (hC.com f x hx).1)
  refine I.one_more P P' C hO hTT hPhi hSig hC' f α.x hCf hcom fun u y hu => disjoint_left.2 fun g hg hg' => ?_
  rw [(hq.csys I hP hTT hC).2 u y hu] at hg
  have hgJ := (Frame.commit_facts hP u y (hC.com u y hu)).2.2.1 hg
  have hgT : g ∈ α.T := by rw [hxT]; exact (mem_sdiff.1 hg').1
  obtain ⟨h1, h2⟩ := h.com u y hu
  refine disjoint_left.1 (hd u) (?_ : g ∈ α.D) (by rw [Ld.cost_full h1 h2]; exact hg)
  rw [hα.2.1]; exact mem_inter.2 ⟨hgT, hgJ⟩

end Core
end EFX.K4
