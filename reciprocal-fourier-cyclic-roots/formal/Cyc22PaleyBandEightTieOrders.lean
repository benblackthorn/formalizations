module

public import Cyc22PaleyBandEightTieUpper

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open Polynomial IntegralJet

variable {p : BandSeven.Parity.Panel} {h : Three} {N : Keys} {u : IntegralDual p.points}
  {b : F[X]} {v : ↥h.sites → F[X]}

theorem tie_first_order (P : Inlet u h.sites N b v) (hs : h.total = 0) :
    p.total * tide h N 1 = 0 := by
  have he := P.grade1 (r := 3) (by decide)
  rw [show 3+1 = 4 from rfl,tie_third_zero P hs (j := 1) (by decide),
    tie_fourth P hs (j := 0) (by decide),(factors p u).1] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (3:F) ≠ 0 by decide) P.unit)
  linear_combination he

theorem tie_second_order (P : Inlet u h.sites N b v) (hs : h.total = 0) :
    h2 p * tide h N 2 = 0 := by
  have he := P.grade2 (r := 3) (by decide)
  rw [show 3+1 = 4 from rfl,show 3+2 = 5 from rfl,
    tie_third_zero P hs (j := 2) (by decide),tie_fourth P hs (j := 1) (by decide),
    tie_fifth P hs (j := 0) (by decide),(factors p u).1,(top_factors p u).1] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (5:F) ≠ 0 by decide) P.unit)
  linear_combination he - 3*b.coeff 1 * tie_first_order P hs

theorem tie_third_order (P : Inlet u h.sites N b v) (hs : h.total = 0) :
    h3 p * (tide h N 3 - h.second*tide h N 1) +
      6*qb p*h.second*tide h N 1 = 0 := by
  have he := P.grade3 (r := 3) (by decide)
  obtain ⟨a₂,a₃,_⟩ := top_factors p u
  rw [show 3+1 = 4 from rfl,show 3+2 = 5 from rfl,show 3+3 = 6 from rfl,
    tie_third P hs,P.low (r := 0) (j := 3) (by decide),tie_r13 P hs,tie_r42 P hs,
    tie_fifth P hs (j := 1) (by decide),tie_sixth P hs (j := 0) (by decide),
    (factors p u).1,a₂,a₃] at he
  apply mul_left_cancel₀ P.unit
  linear_combination -he +
    3*(b.coeff 2 - h.second*qa p*b.coeff 0)*tie_first_order P hs +
    5*b.coeff 1*tie_second_order P hs

theorem tie_centered_third (P : Inlet u h.sites N b v) (hs : h.total = 0)
    (hz : p.total = 0) :
    qb p * (tide h N 3 - 7*h.second*tide h N 1) = 0 := by
  have he := tie_third_order P hs
  rw [h3,hz] at he
  linear_combination -he

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
