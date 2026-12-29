module

public import Cyc22PaleySevenFiveQuintic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.SevenField

namespace FiveSide

/-- Constant coefficient in the wave ansatz for either central choice. -/
abbrev coef0 (central : Bool) (x : ℂ) :=
  if central then 6*x^4+6*x^3-4*x^2-6*x-6 else -2*x^4-4*x^3+6*x^2-4

/-- Linear coefficient in the wave ansatz for either central choice. -/
abbrev coef1 (central : Bool) (x : ℂ) :=
  if central then -5*x^4-7*x^3+8*x^2+3*x-1 else -3*x^4-3*x^3+2*x^2+3*x+3

/-- Quadratic coefficient in the wave ansatz for either central choice. -/
abbrev coef2 (central : Bool) (x : ℂ) :=
  if central then 2*x^4+4*x^3-6*x^2+4 else 4*x^4-6*x^3-16*x^2+8*x+10

/-- Quadratic in the second wave parameter with coefficients in the first. -/
abbrev ansatz (central : Bool) (x y z : ℂ) :=
  coef0 central x + coef1 central x * y + coef2 central x * z

/-- Major signal value from the odd wave and the quadratic ansatz. -/
abbrev majorAt (q : C22ProjectiveRoot) (g : F) (central : Bool) (r : F) :=
  oddWave q g 1 * ansatz central (evenWave q g 1) (evenWave q g r) (evenWave q g (r*2))

/-- Minor signal value given by eleven times the odd wave. -/
abbrev minorAt (q : C22ProjectiveRoot) (g r : F) := 11 * oddWave q g r

theorem major_neg (q : C22ProjectiveRoot) (g : F) (b : Bool) (r : F) :
    majorAt q g b (-r) = majorAt q g b r := by
  unfold majorAt
  rw [neg_mul,even_neg,even_neg]

theorem minor_neg (q : C22ProjectiveRoot) (g r : F) :
    minorAt q g (-r) = -minorAt q g r := by
  rw [minorAt,odd_neg,mul_neg,minorAt]

theorem minor_zero (q : C22ProjectiveRoot) (g : F) :
    minorAt q g 0 = 0 := by rw [minorAt,odd_zero,mul_zero]

end FiveSide

end C22Incidence.SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
