module

public import Cyc22PaleyBandEightTieOrigin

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

/-- Power sum weighted by a triple pulse over a chosen key set. -/
@[expose] def tide (h : Three) (N : Keys) (j : ℕ) := ∑ t ∈ N, t^j*SevenFive.pulse h t

open Polynomial IntegralJet

variable {p : BandSeven.Parity.Panel} {h : Three} {N : Keys} {u : IntegralDual p.points}
  {b : F[X]} {v : ↥h.sites → F[X]}

theorem tie_recenter (hs : h.total = 0) (N : Keys)
    (b : F[X]) (v : ↥h.sites → F[X]) (r j : ℕ) :
    mixAt N b v (r+3) j + h.second * mixAt N b v (r+1) j -
      h.product * mixAt N b v r j = b.coeff j * tide h N r := by
  have hr : Roots h.sites 0 h.second h.product := Three.pulse_roots hs
  have he := SevenSix.identity hr N b v r j
  rw [zero_mul,sub_zero] at he
  exact he

theorem tie_zeroth (P : Inlet u h.sites N b v) (hs : h.total = 0) :
    tide h N 0 = 0 := by
  have he := tie_recenter hs N b v 0 0
  rw [show 0+3 = 3 from rfl,show 0+1 = 1 from rfl,
    P.low (r := 3) (j := 0) (by decide),P.low (r := 1) (j := 0) (by decide),
    P.low (r := 0) (j := 0) (by decide)] at he
  apply mul_left_cancel₀ P.unit
  linear_combination -he

theorem tie_third (P : Inlet u h.sites N b v) (hs : h.total = 0) (j : ℕ) :
    mixAt N b v 3 j = h.product * mixAt N b v 0 j -
      h.second * mixAt N b v 1 j := by
  have he := tie_recenter hs N b v 0 j
  rw [tie_zeroth P hs] at he
  linear_combination he

theorem tie_third_zero (P : Inlet u h.sites N b v) (hs : h.total = 0)
    {j : ℕ} (hj : j ≤ 2) : mixAt N b v 3 j = 0 := by
  rw [tie_third P hs,P.low (r := 0) (j := j) (by omega),P.low (r := 1) (j := j) (by omega),
    mul_zero,mul_zero,sub_zero]

theorem tie_fourth (P : Inlet u h.sites N b v) (hs : h.total = 0)
    {j : ℕ} (hj : j ≤ 1) :
    mixAt N b v 4 j = b.coeff j * tide h N 1 := by
  have he := tie_recenter hs N b v 1 j
  rw [show 1+1 = 2 from rfl,P.low (r := 1) (j := j) (by omega),
    P.low (r := 2) (j := j) (by omega)] at he
  linear_combination he

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
