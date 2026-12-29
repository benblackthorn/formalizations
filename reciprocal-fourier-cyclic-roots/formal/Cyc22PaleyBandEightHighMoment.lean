module

import Cyc22BandEightConstantRowsShore
public import Cyc22PaleyBandEightHighCubic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → apart_neg

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open Polynomial IntegralJet

open BandSeven.Parity

variable {p : Panel} {H : Keys} {u : IntegralDual p.points}
  {b : F[X]} {v : ↥H → F[X]} {A B C d : F}

theorem recur (hc : Roots H A B C) (hd : d ≠ 0) (b : F[X]) (v : ↥H → F[X])
    (n j : ℕ) :
    mixAt (dyad d) b v (n+3) j - A*mixAt (dyad d) b v (n+2) j +
      B*mixAt (dyad d) b v (n+1) j - C*mixAt (dyad d) b v n j =
    b.coeff j * (d^n*cubic A B C d + (-d)^n*cubic A B C (-d)) := by
  rw [identity hc]
  simp [dyad,apart_neg hd]

theorem Inlet.opposite (P : Inlet u H (dyad d) b v) (hc : Roots H A B C)
    (hd : d ≠ 0) : cubic A B C (-d) = -cubic A B C d := by
  have hh := recur hc hd b v 0 0
  rw [show 0+3 = 3 from rfl,show 0+2 = 2 from rfl,show 0+1 = 1 from rfl,
    P.low (r := 3) (j := 0) (by decide),P.low (r := 2) (j := 0) (by decide),
    P.low (r := 1) (j := 0) (by decide),P.low (r := 0) (j := 0) (by decide),
    pow_zero,pow_zero,one_mul,one_mul] at hh
  apply mul_left_cancel₀ P.unit
  linear_combination -hh

theorem Inlet.constant (P : Inlet u H (dyad d) b v) (hc : Roots H A B C)
    (hd : d ≠ 0) : C = -A*d^2 := by
  have he := P.opposite hc hd
  unfold cubic at he
  apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
  linear_combination -he

theorem Inlet.four (P : Inlet u H (dyad d) b v) (hc : Roots H A B C)
    (hd : d ≠ 0) :
    mixAt (dyad d) b v 4 0 = b.coeff 0 * (2*d*cubic A B C d) := by
  have hh := recur hc hd b v 1 0
  rw [show 1+3 = 4 from rfl,show 1+2 = 3 from rfl,show 1+1 = 2 from rfl,
    P.low (r := 3) (j := 0) (by decide),P.low (r := 2) (j := 0) (by decide),
    P.low (r := 1) (j := 0) (by decide),P.opposite hc hd] at hh
  linear_combination hh

theorem Inlet.live (P : Inlet u H (dyad d) b v) (hc : Roots H A B C)
    (hd : d ≠ 0) (ha : Disjoint H (dyad d)) : mixAt (dyad d) b v 4 0 ≠ 0 := by
  rw [P.four hc hd]
  refine mul_ne_zero P.unit (mul_ne_zero
    (mul_ne_zero (show (2:F) ≠ 0 by decide) hd) ?_)
  exact fun he => Finset.disjoint_left.mp ha ((hc d).mp he) (by simp [dyad])

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
