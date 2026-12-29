module

public import Cyc22ZeroRepeatPhysicalLeadingWeight
public import Cyc22ZeroRepeatPhysicalPairGrade13
import Mathlib.LinearAlgebra.Vandermonde

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open Matrix Polynomial
open scoped BigOperators Classical
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] primeFact

theorem vandermonde_translation_det {n : ℕ} (x : Fin n → K) (a : K) :
    (Matrix.vandermonde (fun i => x i-a)).det = (Matrix.vandermonde x).det := by
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  ring

/-- Exact centered-leading reader, with the definition readbacks given
explicitly so no private owner has to become transitively exposed. -/
theorem centered_physical_main_leading_weight
    (C N : Finset K) (sep : Disjoint C N)
    (h : Fin 3 ≃ ↥((C∪N)ᶜ)) (z : Fin 5 → K) (hz : Function.Injective z)
    (i j l y o m : K) (hi : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hN : N = {i,j,l}) (hy : y ≠ 0)
    (rowRead : centeredKeys z o = fun t => z t-o)
    (colRead : centeredKeys (pairedLongLabels (fun t => (h t).val) i j) m =
      fun t => (![ (h 0).val,(h 1).val,(h 2).val,i,j] : Fin 5 → K) t-m)
    (jRead : ∀ x v : Fin 5 → K,
      centeredLeading x v = (288 : K)⁻¹*(Matrix.vandermonde x).det*(Matrix.vandermonde v).det) :
    let H := (C∪N)ᶜ
    let scale := -8*y*(Matrix.vandermonde z).det*
      (Matrix.vandermonde (fun k : Fin 3 => (h k).val)).det*(288 : K)⁻¹ *
      commonKeyWeight H i j l
    scale ≠ 0 ∧
      4*centeredLeading (centeredKeys z o)
        (centeredKeys (pairedLongLabels (fun t => (h t).val) i j) m)*(-2*(y*(i-j))) =
      scale*(keyRootValue C l/((keyRootPoly N).derivative.eval l)) := by
  rw [jRead,rowRead,colRead,vandermonde_translation_det,vandermonde_translation_det]
  exact physical_main_leading_weight C N sep h i j l y (Matrix.vandermonde z).det
    hi hil hjl hN hy (Matrix.det_vandermonde_ne_zero_iff.mpr hz)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
