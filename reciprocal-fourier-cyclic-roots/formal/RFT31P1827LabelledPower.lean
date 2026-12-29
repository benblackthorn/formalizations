module

import RFT31NormalizeLaw
public import RFT31P1827ComplexLags
public import RFT31P26PowerLags
public import RFT31CyclicUnit
import RFT31P17Unit

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate

open P26Certificate (letter)
open P26Transport (amplitude reciprocalLag power_reciprocal_lags)
open CyclicFibre (forward backward unitRow unit_profile)
open P17 (transform)

/-- Squared modulus of a Fourier amplitude for the selected strand. -/
noncomputable abbrev actualPower (p : Fin 29) (b : Bool) (ξ ω t : ℂ) (k : Time) : ℂ :=
  amplitude (letter p b ξ t) ω k * (starRingEnd ℂ) (amplitude (letter p b ξ t) ω k)

theorem unitRow_letter (p : Fin 29) (b : Bool)
    {ξ t : ℂ} (hξ : IsPrimitiveRoot ξ 3) (ht : ‖t‖ = 1) :
    unitRow (letter p b ξ t) := by
  intro j
  rw [letter, norm_mul, norm_pow, norm_zpow, hξ.norm'_eq_one (by decide), ht, one_pow,
    one_zpow, one_mul]

theorem actual_profile (p : Fin 29) (b : Bool)
    {ξ t : ℂ} (hξ : IsPrimitiveRoot ξ 3) (ht : ‖t‖ = 1) (ω : ℂ) (k : Time) :
    BoundaryFibre.profile (forward ω) (backward ω) (letter p b ξ t) k =
      actualPower p b ξ ω t k :=
  unit_profile (unitRow_letter p b hξ ht) ω k

open Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Dephase
  renaming normNe → parameter_ne_zero

/-- Actual positive-frequency power for original P18, shore b.
No quotient, reindexing, or change of the parameter. -/
theorem literalPower18 (b : Bool) {ξ ω t : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (hω : IsPrimitiveRoot ω 26) (ht : ‖t‖ = 1) (k : Time) :
    actualPower 17 b ξ ω t k = transform (lagPolynomial ξ t (a18 b) (a18 b)) ω k := by
  have hlag : reciprocalLag (letter 17 b ξ t) = lagPolynomial ξ t (a18 b) (a18 b) :=
    funext fun h => literalLag18 b h hξ (parameter_ne_zero ht)
  rw [actualPower,
    power_reciprocal_lags _ hω (fun j => P17.unit_product (unitRow_letter 17 b hξ ht j)),
    hlag]

/-- Actual positive-frequency power for original P27, shore b. Its first
and second signed-power arrays deliberately remain distinct. -/
theorem literalPower27 (b : Bool) {ξ ω t : ℂ} (hξ : IsPrimitiveRoot ξ 3)
    (hω : IsPrimitiveRoot ω 26) (ht : ‖t‖ = 1) (k : Time) :
    actualPower 26 b ξ ω t k = transform (lagPolynomial ξ t (a27one b) (a27two b)) ω k := by
  have hlag : reciprocalLag (letter 26 b ξ t) = lagPolynomial ξ t (a27one b) (a27two b) :=
    funext fun h => literalLag27 b h hξ (parameter_ne_zero ht)
  rw [actualPower,
    power_reciprocal_lags _ hω (fun j => P17.unit_product (unitRow_letter 26 b hξ ht j)),
    hlag]

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P1827Certificate
