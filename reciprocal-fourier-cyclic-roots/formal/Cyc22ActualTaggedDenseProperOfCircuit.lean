module

public import Cyc22ActualTaggedCircuitOfFullSupportRelation

/-! Circuit-to-rank-indecomposable transfer on the original labelled C22 forms. -/

public section
noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- A dependent set whose every proper subset has full labelled rank has no
nontrivial disjoint partition with additive rank. -/
theorem c22CentralRank_indecomposable_of_circuit (q : C22ProjectiveRoot)
    (E : Finset FourierTag22)
    (hDep : (c22PhysicalProjectiveDecone q).centralRank E < E.card)
    (hProper : ∀ F : Finset FourierTag22, F ⊆ E → F ≠ E →
      (c22PhysicalProjectiveDecone q).centralRank F = F.card) :
    IsRankIndecomposable (c22PhysicalProjectiveDecone q).centralRank E := by
  unfold IsRankIndecomposable
  rintro ⟨A, B, hA, hB, hDis, hUnion, hRank⟩
  have hASub : A ⊆ E := by
    intro i hi
    rw [← hUnion]
    exact Finset.mem_union.mpr (Or.inl hi)
  have hBSub : B ⊆ E := by
    intro i hi
    rw [← hUnion]
    exact Finset.mem_union.mpr (Or.inr hi)
  have hANe : A ≠ E := by
    intro hAE
    obtain ⟨i, hi⟩ := hB
    have hiA : i ∈ A := hAE.symm ▸ hBSub hi
    exact (Finset.disjoint_left.mp hDis) hiA hi
  have hBNe : B ≠ E := by
    intro hBE
    obtain ⟨i, hi⟩ := hA
    have hiB : i ∈ B := hBE.symm ▸ hASub hi
    exact (Finset.disjoint_left.mp hDis) hi hiB
  have hCard : E.card = A.card + B.card := by
    simpa only [hUnion] using Finset.card_union_of_disjoint hDis
  rw [hProper A hASub hANe, hProper B hBSub hBNe, ← hCard] at hRank
  exact (ne_of_lt hDep) hRank

/-- A single actual rank-21 circuit is dense and proper when the strict rank
increase is supplied at each original label outside its literal set. -/
theorem c22CentralRank_denseProper_of_rank21_le_of_full_support_relation
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hSize : E.card = 22) (hRank : 21 ≤ (c22PhysicalProjectiveDecone q).centralRank E)
    (c : ↥E → ℂ) (hSupport : ∀ j, c j ≠ 0)
    (hRel : (∑ j : ↥E, c j • (c22PhysicalProjectiveDecone q).form j.val) = 0)
    (hOutside : ∀ i : FourierTag22, i ∉ E →
      (c22PhysicalProjectiveDecone q).centralRank E <
        (c22PhysicalProjectiveDecone q).centralRank (insert i E)) :
    IsDenseProperRankFlat (c22PhysicalProjectiveDecone q).centralRank 22 E := by
  obtain ⟨h21, hDep, hProper⟩ :=
    c22CentralRank_circuit_of_rank21_le_of_full_support_relation q E hSize hRank c hSupport hRel
  refine
    { nonempty := Finset.card_pos.mp ?_
      flat := hOutside
      proper := ?_
      indecomposable := c22CentralRank_indecomposable_of_circuit q E hDep hProper }
  · simpa only [hSize] using (show (0 : ℕ) < 22 from by decide)
  · simpa only [h21] using (show (21 : ℕ) < 22 from by decide)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
