module

public import ConductorDescent.Applications.LiftTests
import ConductorDescent.Applications.DigitCounts
import ConductorDescent.Applications.RatioOrder
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Examples of masks and individual lifts

Choose the offsets of six cycles of length five. Delete the initial occurrence of
one. Each resulting row has sum negative one. No pair equation is assumed.
-/

public section

namespace ConductorDescent

private def cycleDigit (b : Fin 6 → Fin 5) (x : Fin 6 × Fin 5) : Fin 25 :=
  finProdFinEquiv (x.2, b x.1)

private def sixCycles : Fin 6 × Fin 5 ≃ Option (CyclicTime 29) :=
  finProdFinEquiv.trans ((finSuccEquiv 29).trans (Equiv.optionCongr Multiplicative.ofAdd))

private def physicalDigits (b : Fin 6 → Fin 5) (x : CyclicTime 29) : Fin 25 :=
  cycleDigit b (sixCycles.symm (some x))

private def lowWord (b : Fin 6 → Fin 5) : ResidueWord :=
  fun x => (physicalDigits b x).val

private theorem normalized_lift {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 25)
    (b : Fin 6 → Fin 5) (hb : b 0 = 0) :
    rowSum (powerRow ξ (physicalDigits b)) = -1 := by
  have hω : IsPrimitiveRoot (ξ ^ 5) 5 := hξ.pow (by decide) (by decide)
  have hg : ∑ j : Fin 5, (ξ ^ 5) ^ j.val = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (ξ ^ 5) ^ j), hω.geom_sum_eq_zero (by decide)]
  have hs : ∑ x, ξ ^ (cycleDigit b x).val = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    change ∑ j : Fin 5, ξ ^ ((b i).val + 5 * j.val) = 0
    simp_rw [pow_add, pow_mul]
    rw [← Finset.mul_sum, hg, mul_zero]
  rw [← sixCycles.symm.sum_comp, Fintype.sum_option] at hs
  have hz : sixCycles.symm none = (0, 0) := rfl
  rw [hz] at hs
  change ξ ^ ((b 0).val + 5 * (0 : Fin 5).val) +
    rowSum (powerRow ξ (physicalDigits b)) = 0 at hs
  rw [hb, Fin.val_zero, Nat.mul_zero, Nat.add_zero, pow_zero] at hs
  exact eq_neg_of_add_eq_zero_right hs

private def offsets (m : Fin 3) (i : Fin 6) : Fin 5 :=
  if i.val = 0 then 0 else if i.val = 1 then 1 else if i.val < 3 + m.val then 2 else 3

private def otherOffsets (i : Fin 6) : Fin 5 :=
  #[0, 1, 2, 3, 0, 0][i.val]'i.isLt

/-- All three allowed sizes of the first two-mask occur on individual normalized
rows of exact conductor 25. -/
theorem example_mask_sizes : ∀ m : Fin 3, ∃ (ξ : ℂ) (A : CyclicTime 29 → ℂ) (u : ResidueWord),
    IsPrimitiveRoot ξ 25 ∧ rowSum A = -1 ∧ IsResidueWord ξ A u ∧
    occupiedResidues u = {0, 1, 2, 3} ∧ (residueMask u 0).card = 4 ∧
    (residueMask u 1).card = 5 ∧ (residueMask u 2).card = 5 * (m.val + 1) ∧
    rowConductor A = 25 := by
  intro m
  have hξ := Complex.isPrimitiveRoot_exp 25 (by decide)
  have hs (i : Fin 3) : occupiedResidues (lowWord (offsets i)) = {0, 1, 2, 3} ∧
      (residueMask (lowWord (offsets i)) 0).card = 4 ∧
      (residueMask (lowWord (offsets i)) 1).card = 5 ∧
      (residueMask (lowWord (offsets i)) 2).card = 5 * (i.val + 1) := by
    revert i
    decide
  obtain ⟨ho, h₀, h₁, h₂⟩ := hs m
  refine ⟨_, _, _, hξ, normalized_lift hξ (offsets m) rfl,
    ⟨physicalDigits (offsets m), fun _ => ⟨rfl, rfl⟩⟩, ho, h₀, h₁, h₂, ?_⟩
  exact conductor_of_distinct_digits (n := 1) hξ (physicalDigits (offsets m))
    (fun _ => rfl) (x := 1) (y := Multiplicative.ofAdd 4) (by decide +revert)

/-- One concrete joint input for the assertion about the two remaining masks. -/
theorem example_remaining_masks : ∃ (ξ : ℂ) (A : CyclicTime 29 → ℂ) (u : ResidueWord),
    IsPrimitiveRoot ξ 25 ∧ rowSum A = -1 ∧ IsResidueWord ξ A u ∧
    occupiedResidues u = {0, 1, 2, 3} ∧ (residueMask u 0).card = 4 ∧
    (residueMask u 1).card = 5 ∧ (residueMask u 2).card = 10 ∧ rowConductor A = 25 :=
  example_mask_sizes 1

/-- A concrete linked frame has normalized single-row lifts, but its bin of
difference three at lag one already rules out every simultaneous lift. -/
theorem example_rejected_frame : ∃ (ξ : ℂ) (A B : CyclicTime 29 → ℂ) (u v : ResidueWord),
    IsPrimitiveRoot ξ 25 ∧ rowSum A = -1 ∧ rowSum B = -1 ∧
    IsResidueWord ξ A u ∧ IsResidueWord ξ B v ∧
    occupiedResidues u = {0, 1, 2, 3} ∧ occupiedResidues v = {0, 1, 2, 3} ∧
    (residueMask u 0).card = 4 ∧ (residueMask v 0).card = 14 ∧
    (residueMask u 1).card = 5 ∧ (residueMask v 1).card = 5 ∧
    (∃ t : CyclicTime 29, (residueMask u 1).image (fun j => t * j⁻¹) = residueMask v 1) ∧
    (residueMask u 2).card = 10 ∧ (residueMask v 2).card = 5 ∧
    ¬ ∃ (η : ℂ) (C D : CyclicTime 29 → ℂ), IsPrimitiveRoot η 25 ∧
      (C, D) ∈ normalizedPairs 25 (CyclicTime 29) ∧
      IsResidueWord η C u ∧ IsResidueWord η D v := by
  have hξ := Complex.isPrimitiveRoot_exp 25 (by decide)
  refine ⟨_, _, _, lowWord (offsets 1), lowWord otherOffsets, hξ,
    normalized_lift hξ (offsets 1) rfl, normalized_lift hξ otherOffsets rfl,
    ⟨physicalDigits (offsets 1), fun _ => ⟨rfl, rfl⟩⟩,
    ⟨physicalDigits otherOffsets, fun _ => ⟨rfl, rfl⟩⟩,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  rintro ⟨η, C, D, hη, hCD, he, hf⟩
  have h := (lift_tests hη hCD he hf).1.bin_zero (d := 3) (by decide) (Multiplicative.ofAdd 1)
  exact (by decide : transitions (lowWord (offsets 1)) (Multiplicative.ofAdd 1) (bin 3) +
    transitions (lowWord otherOffsets) (Multiplicative.ofAdd 1) (bin 3) ≠ 0) h

/-- Words with the required support and reflection at residue one. The two-masks
have different sizes here, so no reflection can match them. -/
theorem example_linked_masks : ∃ u v : ResidueWord,
    occupiedResidues u = {0, 1, 2, 3} ∧ occupiedResidues v = {0, 1, 2, 3} ∧
    (residueMask u 0).card = 4 ∧ (residueMask v 0).card = 14 ∧
    (residueMask u 1).card = 5 ∧ (residueMask v 1).card = 5 ∧
    (∃ t : CyclicTime 29, (residueMask u 1).image (fun j => t * j⁻¹) = residueMask v 1) ∧
    (residueMask u 2).card = 10 ∧ (residueMask v 2).card = 5 := by
  obtain ⟨_,_,_,u,v,_,_,_,_,_,hu,hv,hx,hy,hd,he,hl,hc,hf,_⟩ := example_rejected_frame
  exact ⟨u,v,hu,hv,hx,hy,hd,he,hl,hc,hf⟩

end ConductorDescent
