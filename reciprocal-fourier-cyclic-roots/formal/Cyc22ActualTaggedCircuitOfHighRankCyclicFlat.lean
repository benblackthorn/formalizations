module

public import Cyc22ActualBalancedProperCyclicFlatComplement
public import Mathlib.Data.Finset.Sum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

public section

/-! A literal proper balanced cyclic C22 flat on twenty-two labels is a circuit once its central
rank is at least twenty-one. Properness gives equality. The actual no-coloop field gives rank
twenty-one on each one-label deletion, which has exactly twenty-one labels. Full rank on the
deletion gives independence, inherited by every proper subset. No relation or full-support
witness is a hypothesis. This consumes a rank lower bound; it does not exclude rank twenty. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem c22Actual_independent_of_maximal_centralRank
    (q : C22ProjectiveRoot) (S : Finset FourierTag22)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank S = S.card) :
    LinearIndependent ℂ (fun i : ↥S => (c22PhysicalProjectiveDecone q).form i.val) := by
  let v : ↥S → C22ProjectiveForm := fun i => (c22PhysicalProjectiveDecone q).form i.val
  let L := Fintype.linearCombination ℂ v
  let : FiniteDimensional ℂ (↥S → ℂ) := Module.Finite.of_basis (Pi.basisFun ℂ ↥S)
  have hRange : Module.finrank ℂ L.range = S.card := by
    rw [show L.range = Submodule.span ℂ (Set.range v) from Fintype.range_linearCombination ℂ v]
    exact hRank
  have hDomain : Module.finrank ℂ (↥S → ℂ) = S.card :=
    (Module.finrank_pi ℂ).trans (Fintype.card_coe S)
  have hRankNullity := LinearMap.finrank_range_add_finrank_ker L
  rw [hRange,hDomain] at hRankNullity
  have hKerZero : Module.finrank ℂ L.ker = 0 := by omega
  apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
  change Function.Injective L
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hKerZero)

/-- Maximal actual labelled rank is inherited by literal subfamilies. -/
theorem c22Actual_centralRank_eq_card_of_subset_of_maximal
    (q : C22ProjectiveRoot) (S F : Finset FourierTag22)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank S = S.card) (hSub : F ⊆ S) :
    (c22PhysicalProjectiveDecone q).centralRank F = F.card := by
  let inc : ↥F → ↥S := fun i => ⟨i.val,hSub i.property⟩
  have hInc : Function.Injective inc := by
    intro i j hij
    apply Subtype.ext
    exact congrArg (fun k : ↥S => k.val) hij
  have hInd : LinearIndependent ℂ (fun i : ↥F => (c22PhysicalProjectiveDecone q).form i.val) :=
    (c22Actual_independent_of_maximal_centralRank q S hRank).comp inc hInc
  exact (finrank_span_eq_card hInd).trans (Fintype.card_coe F)

/-- This is the actual pointwise circuit conclusion, with no supplied
full-support relation. The only missing rank input is the lower bound. -/
theorem c22Actual_circuit_of_properBalancedCyclicFlat_of_rank21_le
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hSize : E.card = 22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLower : 21 ≤ (c22PhysicalProjectiveDecone q).centralRank E) :
    (c22PhysicalProjectiveDecone q).centralRank E = 21 ∧
      (c22PhysicalProjectiveDecone q).centralRank E < E.card ∧
      ∀ F : Finset FourierTag22, F ⊆ E → F ≠ E →
        (c22PhysicalProjectiveDecone q).centralRank F = F.card := by
  have hProper := hCyc.proper
  have hEq : (c22PhysicalProjectiveDecone q).centralRank E = 21 := by omega
  refine ⟨hEq,(by simpa only [hSize] using hProper),?_⟩
  intro F hSub hNe
  have hNot : ¬ E ⊆ F := fun h => hNe (Finset.Subset.antisymm hSub h)
  obtain ⟨i,hiE,hiF⟩ := Finset.not_subset.mp hNot
  have hEraseCard : (E.erase i).card = 21 := by
    rw [Finset.card_erase_of_mem hiE,hSize]
  have hEraseRank : (c22PhysicalProjectiveDecone q).centralRank (E.erase i) = (E.erase i).card :=
    (hCyc.noColoop i hiE).trans (hEq.trans hEraseCard.symm)
  have hSubErase : F ⊆ E.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun h => hiF (h ▸ hj),hSub hj⟩
  exact c22Actual_centralRank_eq_card_of_subset_of_maximal q (E.erase i) F hEraseRank hSubErase

theorem c22Actual_midpoint_circuit_of_rank21_le
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hLower : 21 ≤ (c22PhysicalProjectiveDecone q).centralRank E) :
    (c22PhysicalProjectiveDecone q).centralRank E = 21 ∧
      (c22PhysicalProjectiveDecone q).centralRank E < E.card ∧
      ∀ F : Finset FourierTag22, F ⊆ E → F ≠ E →
        (c22PhysicalProjectiveDecone q).centralRank F = F.card :=
  c22Actual_circuit_of_properBalancedCyclicFlat_of_rank21_le q E
    (by rw [← Finset.card_toLeft_add_card_toRight,hLeft,hRight]) hCyc hLower

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
