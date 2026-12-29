module

public import BHCatalogueOctic
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! The powers with exponents zero through three are rationally independent.
Expansion in this basis uses the same four signed counts for orthogonality
and for its rational linearization. -/

public section

noncomputable section
namespace BHCatalogue

open BHPrintedPair.P8 (positive atFirst)
open scoped ComplexConjugate

private theorem independent_powers :
    LinearIndependent ℚ (fun t : Fin 4 => positive 8 ^ t.val) := by
  have degree : (minpoly ℚ (positive 8)).natDegree = 4 := by
    rw [← primitive.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat (by decide)), Polynomial.natDegree_cyclotomic]
    decide
  have h := linearIndependent_pow (K := ℚ) (positive 8)
  rw [degree] at h
  exact h

private theorem expansion (z : ZMod 8) :
    positive 8 ^ z.val =
      ∑ t : Fin 4, ((coeff false t z).1 : ℂ) * positive 8 ^ t.val := by
  have h5 : positive 8 ^ 5 = -positive 8 := by rw [pow_succ, fourth, neg_one_mul]
  have h6 : positive 8 ^ 6 = -(positive 8 ^ 2) := by
    rw [show 6 = 4 + 2 by rfl, pow_add, fourth, neg_one_mul]
  have h7 : positive 8 ^ 7 = -(positive 8 ^ 3) := by
    rw [show 7 = 4 + 3 by rfl, pow_add, fourth, neg_one_mul]
  rw [Fin.sum_univ_four]
  change Fin 8 at z
  fin_cases z <;> norm_num [coeff, ZMod.val, fourth, h5, h6, h7]

/-- Testing a rational combination of a row's phase ratios is equivalent
to testing the four signed rational coefficient sums. -/
theorem rational_zero (e : Board) (i k : I) (a : I → ℚ) :
    (∑ j, matrix e i j * conj (matrix e k j) * (a j : ℂ)) = 0 ↔
    ∀ t, (∑ j, ((coeff false t (e i j - e k j)).1 : ℚ) * a j) = 0 := by
  let c (t : Fin 4) : ℚ := ∑ j, ((coeff false t (e i j - e k j)).1 : ℚ) * a j
  have collect : (∑ j, matrix e i j * conj (matrix e k j) * (a j : ℂ)) =
      ∑ t : Fin 4, c t • (positive 8 ^ t.val) := by
    simp only [ratio, expansion, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    simp only [c, Rat.smul_def, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [collect]
  constructor
  · exact Fintype.linearIndependent_iff.mp independent_powers c
  · intro h
    exact Finset.sum_eq_zero fun t _ => by rw [show c t = 0 from h t, zero_smul]

/-- The rational split system is the actual rational phase tangent at the
positive eighth-root matrix, with row and column zero fixed. -/
theorem system_rat (e : Board) :
    system false (0 : ℚ) e = atFirst (Rat.castHom ℂ) (matrix e) 0 := by
  apply system_of_ordered
  · intro x
    exact map_ratCast (conj : ℂ →+* ℂ) x
  · intro X i k
    change (∑ j, matrix e i j * conj (matrix e k j) *
      ((X i j : ℂ) - (X k j : ℂ))) = 0 ↔ _
    simpa only [Rat.cast_sub, row, zero_mul, add_zero] using
      rational_zero e i k (fun j => X i j - X k j)

end BHCatalogue
end
