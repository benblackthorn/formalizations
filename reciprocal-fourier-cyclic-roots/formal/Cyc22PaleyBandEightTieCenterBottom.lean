module

public import Cyc22PaleyBandEightTieOrders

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

theorem tie_r04 (P : Inlet u h.sites N b v) (hs : h.total = 0) :
    mixAt N b v 0 4 = 6*qc p*(b.coeff 0*tide h N 1) := by
  have he := grade4 P (r := 0) (by decide)
  rw [amp_gap (by decide : 0 < 1) (show 0+1 < p.points.card by rw [p.card]; decide),
    amp_gap (by decide : 0 < 2) (show 0+2 < p.points.card by rw [p.card]; decide),
    amp_gap (by decide : 0 < 3) (show 0+3 < p.points.card by rw [p.card]; decide),
    show 0+4 = 4 from rfl,tie_fourth P hs (j := 0) (by decide),amp04] at he
  linear_combination he

theorem tie_r14 (P : Inlet u h.sites N b v) (hs : h.total = 0)
    (h₂ : tide h N 2 = 0) :
    mixAt N b v 1 4 = 6*qb p*(b.coeff 1*tide h N 1) := by
  have he := grade4 P (r := 1) (by decide)
  rw [amp_gap (by decide : 0 < 1) (show 1+1 < p.points.card by rw [p.card]; decide),
    amp_gap (by decide : 0 < 2) (show 1+2 < p.points.card by rw [p.card]; decide),
    show 1+3 = 4 from rfl,show 1+4 = 5 from rfl,tie_fourth P hs (j := 1) (by decide),
    tie_fifth P hs (j := 0) (by decide),(factors p u).2.2.1,h₂] at he
  linear_combination he

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
