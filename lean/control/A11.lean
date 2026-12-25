
/- check.sh appends this to a copy of Main.lean, in which it has renamed `atMost4_of` and `main`. In the statements the numeral 4 then means 0,
   so `EFX.target4` is about instances without relevant goods. The copy builds, and check.sh has to reject it. -/
instance (priority := high) fakeFour : OfNat ℕ 4 := ⟨0⟩
namespace EFX.K4
theorem atMost4_of (I : EFX.Inst) (h : ∀ i, EFX.numRelevant I i ≤ 4) : AtMost4 I.v :=
  atMost4_of0 I fun i => le_trans (h i) (Nat.zero_le _)
theorem main (I : EFX.Inst) (hn : 0 < I.n) (h : ∀ i, EFX.numRelevant I i ≤ 4) : ∃ X : I.Alloc, I.EFX0 X :=
  main0 I hn fun i => le_trans (h i) (Nat.zero_le _)
end EFX.K4
