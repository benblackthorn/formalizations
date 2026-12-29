module

public import Cyc22PaleyBandEightTieCenterBottom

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

theorem tie_r52 (P : Inlet u h.sites N b v) (hs : h.total = 0)
    (h₂ : tide h N 2 = 0) :
    mixAt N b v 5 2 = h.product*qa p*b.coeff 0*tide h N 1 := by
  have he := tie_recenter hs N b v 2 2
  rw [show 2+1 = 3 from rfl,tie_third_zero P hs (j := 2) (by decide),tie_r22 P hs,h₂] at he
  linear_combination he

theorem tie_r70 (P : Inlet u h.sites N b v) (hs : h.total = 0)
    (h₂ : tide h N 2 = 0) :
    mixAt N b v 7 0 = b.coeff 0*(tide h N 4+h.product*tide h N 1) := by
  have he := tie_recenter hs N b v 4 0
  rw [show 4+1 = 5 from rfl,tie_fifth P hs (j := 0) (by decide),
    tie_fourth P hs (j := 0) (by decide),h₂] at he
  linear_combination he

theorem tie_center_second (P : Inlet u h.sites N b v) (hs : h.total = 0)
    (hz : p.total = 0) (hq : qa p ≠ 0) : tide h N 2 = 0 := by
  have he := tie_second_order P hs
  rw [h2,hz,zero_pow (by decide : 2 ≠ 0),zero_sub] at he
  exact (mul_eq_zero.mp he).resolve_left (neg_ne_zero.mpr hq)

/-- The qb terms at order four cancel exactly by the preceding third
order; qb is not assumed zero. The factor on μ₁ is 3Q²+R. -/
theorem tie_center_fourth (P : Inlet u h.sites N b v) (hs : h.total = 0)
    (hz : p.total = 0) (h₂ : tide h N 2 = 0) :
    ((qa p)^2-qc p)*tide h N 4+(3*(qa p)^2+qc p)*h.product*tide h N 1 = 0 := by
  have he := grade4 P (r := 3) (by decide)
  obtain ⟨ha,hb⟩ := (factors p u).2.2.2 hz
  rw [show 3+2 = 5 from rfl,show 3+3 = 6 from rfl,show 3+4 = 7 from rfl,
    tie_third P hs,tie_r04 P hs,tie_r14 P hs h₂,tie_r52 P hs h₂,tie_sixth P hs (j := 1) (by decide),
    tie_r70 P hs h₂,(factors p u).1,hz,ha,hb,(top_factors p u).2.2 hz] at he
  apply mul_left_cancel₀ (mul_ne_zero (show (3:F) ≠ 0 by decide) P.unit)
  have char11 : (11 : F) = 0 := by decide
  linear_combination he - b.coeff 1*tie_centered_third P hs hz +
    (qa p)^2*h.product*b.coeff 0*tide h N 1*char11

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
