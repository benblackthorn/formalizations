module

public import Cyc22DigitsLabelCentralFlatJetWindowHigh

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Scale factor for each of the four indexed tests. -/
abbrev testScale (i : Fin 4) : F := ![(20 : F),140,70,42] i
/-- Negative nine times the two label Vandermonde products. -/
abbrev factor (y t : Labels) := -(9 : F)*vdm y*vdm t

/-- Four residue expressions of increasing order in the phase and moments. -/
abbrev residue (i : Fin 4) (d h j : F) : F :=
  ![(1 : F),d,8*d^2+h,40*d^3+15*d*h+6*j] i

/-- Difference of the phases for the two pairs of triples. -/
abbrev driftPhase (y t x z : Labels) := phase y x - phase t z
/-- Sum of two products of second centered moments. -/
abbrev quadratic (y t x z : Labels) := sqr y*sqr x + sqr t*sqr z
/-- Difference of two products of third centered moments. -/
abbrev cubic (y t x z : Labels) := cub y*cub x - cub t*cub z

/-- Translation terms stay until an actual mean equation
allows them to be removed. -/
abbrev test (i : Fin 4) (y t x z : Labels) :=
  residue i (driftPhase y t x z) (quadratic y t x z) (cubic y t x z)

theorem factor_ne {y t : Labels} (hy : Clean y) (ht : Clean t) (i : Fin 4) :
    testScale i * factor y t ≠ 0 := by
  have hi : testScale i ≠ 0 := by fin_cases i <;> decide
  exact mul_ne_zero hi
    (mul_ne_zero (mul_ne_zero (by decide : -(9 : F) ≠ 0) (vdm_ne hy)) (vdm_ne ht))

theorem phase_neg (t z : Labels) : phase (-t) z = -phase t z := by
  rw [phase,phase,mean_neg]
  ring

theorem phase_read (i : Fin 4) (y t x z : Labels) :
    sample (conv (rowAt y x) (rowAt (-t) z)) (i.val+6) =
      testScale i * factor y t * (vdm x * vdm z * test i y t x z) := by
  have p := row_profile y x
  have q := row_profile (-t) z
  fin_cases i
  · change sample _ 6 = 20 * factor y t * (vdm x * vdm z * 1)
    rw [window_six p q,vdm_neg]
    unfold factor
    generalize vdm y = a, vdm t = b, vdm x = c, vdm z = d
    ring
  · change sample _ 7 = 140 * factor y t * (vdm x * vdm z * driftPhase y t x z)
    rw [window_seven p q,vdm_neg,phase_neg]
    unfold factor driftPhase
    generalize vdm y = a, vdm t = b, vdm x = c, vdm z = d
    generalize phase y x = u, phase t z = v
    ring
  · change sample _ 8 = 70 * factor y t *
      (vdm x * vdm z * (8*(driftPhase y t x z)^2 + quadratic y t x z))
    rw [window_eight p q,vdm_neg,phase_neg,sqr_neg]
    unfold factor driftPhase quadratic
    generalize vdm y = a, vdm t = b, vdm x = c, vdm z = d
    generalize phase y x = u, phase t z = v
    generalize sqr y = e, sqr t = f, sqr x = g, sqr z = h
    ring
  · change sample _ 9 = 42 * factor y t *
      (vdm x * vdm z *
        (40*(driftPhase y t x z)^3 + 15*driftPhase y t x z*quadratic y t x z +
          6*cubic y t x z))
    rw [window_nine p q,vdm_neg,phase_neg,sqr_neg,cub_neg]
    unfold factor driftPhase quadratic cubic
    generalize vdm y = a, vdm t = b, vdm x = c, vdm z = d
    generalize phase y x = u, phase t z = v
    generalize sqr y = e, sqr t = f, sqr x = g, sqr z = h
    generalize cub y = m, cub t = n, cub x = r, cub z = s
    ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
