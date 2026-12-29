module

public import Cyc22PaleyBandEightTieFlux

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

theorem tie_fifth (P : Inlet u h.sites N b v) (hs : h.total = 0)
    {j : ℕ} (hj : j ≤ 1) :
    mixAt N b v 5 j = b.coeff j * tide h N 2 := by
  have he := tie_recenter hs N b v 2 j
  rw [show 2+1 = 3 from rfl,tie_third_zero P hs (j := j) (by omega),
    P.low (r := 2) (j := j) (by omega)] at he
  linear_combination he

theorem tie_sixth (P : Inlet u h.sites N b v) (hs : h.total = 0)
    {j : ℕ} (hj : j ≤ 1) :
    mixAt N b v 6 j = b.coeff j * (tide h N 3 - h.second * tide h N 1) := by
  have he := tie_recenter hs N b v 3 j
  rw [show 3+1 = 4 from rfl,tie_third_zero P hs (j := j) (by omega),
    tie_fourth P hs hj] at he
  linear_combination he

theorem tie_r22 (P : Inlet u h.sites N b v) (hs : h.total = 0) :
    mixAt N b v 2 2 = qa p * (b.coeff 0 * tide h N 1) := by
  have he := P.grade2 (r := 2) (by decide)
  rw [show 2+1 = 3 from rfl,show 2+2 = 4 from rfl,tie_third_zero P hs (j := 1) (by decide),
    tie_fourth P hs (j := 0) (by decide),(factors p u).2.1] at he
  linear_combination he

theorem tie_r42 (P : Inlet u h.sites N b v) (hs : h.total = 0) :
    mixAt N b v 4 2 =
    (b.coeff 2 - h.second * qa p * b.coeff 0) * tide h N 1 := by
  have he := tie_recenter hs N b v 1 2
  rw [show 1+1 = 2 from rfl,tie_r22 P hs,P.low (r := 1) (j := 2) (by decide)] at he
  linear_combination he

theorem tie_r13 (P : Inlet u h.sites N b v) (hs : h.total = 0) :
    mixAt N b v 1 3 = 6 * qb p * (b.coeff 0 * tide h N 1) := by
  have he := P.grade3 (r := 1) (by decide)
  rw [show 1+1 = 2 from rfl,show 1+2 = 3 from rfl,show 1+3 = 4 from rfl,
    amp_gap (by decide : 0 < 1) (show 1+1 < p.points.card by rw [p.card]; decide),
    tie_third_zero P hs (j := 1) (by decide),tie_fourth P hs (j := 0) (by decide),
    (factors p u).2.2.1] at he
  linear_combination he

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
