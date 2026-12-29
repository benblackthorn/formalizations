module

public import BHCatalogueRational
public import BHT11AmplifyStatement

/-! A signed difference count is precisely one of the rational coefficients
of a row inner product. All entries already lie on the unit circle. -/

public section

namespace BHCatalogue

open BHPrintedPair.P8 (positive)
open scoped ComplexConjugate

private theorem signed_count (z : ZMod 8) (t : Fin 4) :
    ((coeff false t z).1 : ℚ) = (if z.val = t.val then 1 else 0) -
      (if z.val = t.val + 4 then 1 else 0) := by
  by_cases a : z.val = t.val
  · simp [coeff, a]
  · by_cases b : z.val = t.val + 4 <;> simp [coeff, a, b]

private theorem pair_iff (e : Board) (i k : I) :
    (∑ j, matrix e i j * conj (matrix e k j)) = 0 ↔
    ∀ t : Fin 4,
      (Finset.univ.filter fun j => (e i j - e k j).val = t.val).card =
      (Finset.univ.filter fun j => (e i j - e k j).val = t.val + 4).card := by
  have q := rational_zero e i k (fun _ => 1)
  simp only [Rat.cast_one, mul_one, signed_count, Finset.sum_sub_distrib, Finset.sum_boole,
    sub_eq_zero, Nat.cast_inj] at q
  exact q

/-- Opposite difference counts are sufficient for the complete Hadamard conditions. -/
theorem hadamard_of_balanced {e : Board} (h : Balanced e) :
    BHT11Amplify.hadamard (matrix e) := by
  have unit (i j : I) : matrix e i j * conj (matrix e i j) = 1 := by
    rw [ratio, sub_self, ZMod.val_zero, pow_zero]
  refine ⟨unit, ?_, ?_⟩
  · intro i
    simp [unit]
  · intro i k ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (pair_iff e i k).mpr (h i k lt)
    · have rev := congrArg (conj : ℂ →+* ℂ) ((pair_iff e k i).mpr (h k i gt))
      simp only [map_sum, map_mul, starRingEnd_self_apply, map_zero] at rev
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) rev
      exact mul_comm _ _

end BHCatalogue
