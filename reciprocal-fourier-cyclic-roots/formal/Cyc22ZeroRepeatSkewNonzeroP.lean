module

public import Cyc22ZeroRepeatSkewChartPolynomials
public import Cyc22TwelveCyclotomic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.SkewPositive

open Polynomial
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve (phase)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Fold
  (constant)
open scoped BigOperators
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem nonuniform_P (t : Fin 3) : ∃ j : K, (signature t).P j ≠ (signature t).P 10 := by
  fin_cases t
  · exact ⟨1,by decide⟩
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩

/-- A real same-q nonzero: if the evaluated P vanished, prime cyclotomic
rigidity would make its literal integer exponent coefficients constant,
after faithfully reindexing via the chosen nonzero physical unit. -/
theorem physical_P_ne (q : C22ProjectiveRoot) (u : K) (hu : u ≠ 0) (t : Fin 3) :
    evaluate q u (signature t).P ≠ 0 := by
  classical
  intro zero
  let e : K ≃ K := Equiv.mulLeft₀ u hu
  let r : K → ℚ := fun j => ((signature t).P (e.symm j) : ℚ)
  have s : (∑ j : K, algebraMap ℚ ℂ (r j)*phase q j) = 0 := by
    rw [← e.sum_comp (fun j => algebraMap ℚ ℂ (r j)*phase q j)]
    simp only [r,e.symm_apply_apply]
    simpa [e,evaluate] using zero
  have uniform := constant q s
  obtain ⟨j,hj⟩ := nonuniform_P t
  apply hj
  have equal := (uniform (e j)).trans (uniform (e 10)).symm
  change (((signature t).P (e.symm (e j)) : ℤ) : ℚ) =
    (((signature t).P (e.symm (e 10)) : ℤ) : ℚ) at equal
  simpa only [e.symm_apply_apply,Int.cast_inj] using equal

end RF.CyclicRootRoles.At22.SkewPositive
