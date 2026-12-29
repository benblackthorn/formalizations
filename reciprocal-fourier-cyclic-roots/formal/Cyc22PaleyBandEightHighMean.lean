module

public import Cyc22PaleyBandEightHighMoment

public section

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

theorem Inlet.third (P : Inlet u H (dyad d) b v) (hc : Roots H A B C)
    (hd : d ≠ 0) {j : ℕ} (hj : j ≤ 3) :
    mixAt (dyad d) b v 3 j =
    A*mixAt (dyad d) b v 2 j - B*mixAt (dyad d) b v 1 j := by
  have he := recur hc hd b v 0 j
  rw [P.opposite hc hd,P.low (r := 0) (j := j) (by omega),
    pow_zero,pow_zero,one_mul,one_mul] at he
  linear_combination he

theorem Inlet.third_one (P : Inlet u H (dyad d) b v) (hc : Roots H A B C)
    (hd : d ≠ 0) : mixAt (dyad d) b v 3 1 = 0 := by
  rw [P.third hc hd (j := 1) (by decide),P.low (r := 2) (j := 1) (by decide),
    P.low (r := 1) (j := 1) (by decide),mul_zero,mul_zero,sub_zero]

theorem Inlet.fifth (P : Inlet u H (dyad d) b v) (hc : Roots H A B C)
    (hd : d ≠ 0) {j : ℕ} (hj : j ≤ 1) :
    mixAt (dyad d) b v 5 j = A*mixAt (dyad d) b v 4 j := by
  have he := recur hc hd b v 2 j
  have h₃ : mixAt (dyad d) b v 3 j = 0 := by
    rw [P.third hc hd (j := j) (by omega),P.low (r := 2) (j := j) (by omega),
      P.low (r := 1) (j := j) (by omega),mul_zero,mul_zero,sub_zero]
  rw [show 2+1 = 3 from rfl,h₃,P.low (r := 2) (j := j) (by omega),
    P.opposite hc hd] at he
  linear_combination he

/-- The common scalar M₄ is live, so the grade-one obstruction really
forces the mean of the four missing frequencies rather than a product. -/
theorem Inlet.center (P : Inlet u H (dyad d) b v) (hc : Roots H A B C)
    (hd : d ≠ 0) (ha : Disjoint H (dyad d)) : p.total = 0 := by
  have he := P.grade1 (r := 3) (by decide)
  rw [P.third_one hc hd,(factors p u).1,show 3+1 = 4 from rfl,zero_add] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (P.live hc hd ha))).resolve_left (by decide)

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
