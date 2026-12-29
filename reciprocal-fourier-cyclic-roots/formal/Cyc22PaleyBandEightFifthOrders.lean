module

public import Cyc22PaleyBandEightFifthCoefficients

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial IntegralJet

variable {p : BandSeven.Parity.Panel} {h n : Three} {u : IntegralDual p.points}
  {b : F[X]} {v : ↥h.sites → F[X]}

theorem first_order (P : Inlet u h.sites n.sites b v) (hs : h.total = 0) :
    p.total * flux h n 1 = 0 := by
  have he := P.grade1 (r := 3) (by decide)
  rw [show 3+1 = 4 from rfl,third_zero P hs (j := 1) (by decide),
    fourth P hs (j := 0) (by decide),(factors p u).1] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (3:F) ≠ 0 by decide) P.unit)
  linear_combination he

theorem second_order (P : Inlet u h.sites n.sites b v) (hs : h.total = 0) :
    h2 p * flux h n 2 = 0 := by
  have he := P.grade2 (r := 3) (by decide)
  rw [show 3+1 = 4 from rfl,show 3+2 = 5 from rfl,
    third_zero P hs (j := 2) (by decide),fourth P hs (j := 1) (by decide),
    fifth P hs (j := 0) (by decide),(factors p u).1,(top_factors p u).1] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (5:F) ≠ 0 by decide) P.unit)
  linear_combination he - 3*b.coeff 1 * first_order P hs

theorem third_order (P : Inlet u h.sites n.sites b v) (hs : h.total = 0) :
    h3 p * (flux h n 3 - h.second*flux h n 1) +
      6*qb p*h.second*flux h n 1 = 0 := by
  have he := P.grade3 (r := 3) (by decide)
  obtain ⟨a₂,a₃,_⟩ := top_factors p u
  rw [show 3+1 = 4 from rfl,show 3+2 = 5 from rfl,show 3+3 = 6 from rfl,
    third P hs,P.low (r := 0) (j := 3) (by decide),r13 P hs,r42 P hs,
    fifth P hs (j := 1) (by decide),sixth P hs (j := 0) (by decide),
    (factors p u).1,a₂,a₃] at he
  apply mul_left_cancel₀ P.unit
  linear_combination -he +
    3*(b.coeff 2 - h.second*qa p*b.coeff 0)*first_order P hs +
    5*b.coeff 1*second_order P hs

theorem centered_third (P : Inlet u h.sites n.sites b v) (hs : h.total = 0)
    (hz : p.total = 0) :
    qb p * (flux h n 3 - 7*h.second*flux h n 1) = 0 := by
  have he := third_order P hs
  rw [h3,hz] at he
  linear_combination -he

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
