module

public import ArrangementSolution
public import RFT41BalancedWitness
import RFT41OrdinaryStatements
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Examples for the two comparison statements. -/

public section
namespace ReciprocalArrangements
open scoped Classical
open BoundaryFibre Physical.Displayed

/-- At two sites the length is two, and both a strictly positive principal
power and its zero endpoint give finite fibres. -/
theorem twoSites :
    (Module.finrank ℂ (idealScheme (ZMod 2)) : ℤ) = 2 ∧
    finiteFibre (fun (χ : AddChar (ZMod 2) ℂ) g => χ g)
      (fun χ g => χ (-g)) (negativePowers (ZMod 2) 1) 0 ∧
    finiteFibre (fun (χ : AddChar (ZMod 2) ℂ) g => χ g)
      (fun χ g => χ (-g)) (negativePowers (ZMod 2) 2) 0 := by
  obtain ⟨_, _, length, prime, negative⟩ := finiteFourierProfiles (ZMod 2)
  have card : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  refine ⟨?_, negative 1 (by norm_num [card]), negative 2 (by norm_num [card])⟩
  rw [(length (by rw [card]; decide)).2.1, prime inferInstance (by rw [card]; decide), card]
  decide

end ReciprocalArrangements

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary.FiveForms
open Module

/-- For the five planes with weights 1, 1, −2, 3, −3 the triangle is the
only nonempty proper connected flat with zero weight sum. The correction
is exactly one. -/
theorem triangleLoss :
    Tame (complement forms) ∧ criticalLength forms weights (ordChi (complement forms) - 1) := by
  have hw (i : Fin 5) : weights i ≠ 0 := by
    fin_cases i <;> norm_num [weights, integerWeights]
  have ht : ∑ i, weights i = 0 := by
    rw [show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide]
    norm_num [weights, integerWeights]
  have unique (R : Finset (Fin 5)) (h : balancedFlat forms weights R) : R = triangle := by
    obtain ⟨a, ha⟩ := Nat.card_eq_one_iff_exists.mp one_flat
    exact congrArg Subtype.val ((ha ⟨R, h⟩).trans (ha ⟨triangle, balanced_circuit.1⟩).symm)
  have applyLoss : ordinaryClaim forms weights := ReciprocalArrangements.circuitLength forms weights
  have result := applyLoss spanning distinct_kernels forms_ne_zero hw ht
    (fun R h => (unique R h).symm ▸ balanced_circuit.2)
    (fun R h => (unique R h).symm ▸ triangle_normal)
  rw [finrank_pi, Fintype.card_fin, one_flat] at result
  norm_num at result
  exact result

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary.FiveForms
