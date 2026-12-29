module

public import Cyc22PaleyBandEightFifthOrigin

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

/-- Depressed cubic formed from the second symmetric sum and product of a triple. -/
@[expose] def pulse (h : Three) (t : F) := cubic 0 h.second h.product t

/-- Power moment of the cubic pulse over the second triple. -/
@[expose] def flux (h n : Three) (j : ℕ) := ∑ t ∈ n.sites, t^j*pulse h t

open Polynomial IntegralJet

variable {p : BandSeven.Parity.Panel} {h n : Three} {u : IntegralDual p.points}
  {b : F[X]} {v : ↥h.sites → F[X]}

theorem Three.pulse_roots (hs : h.total = 0) (t : F) :
    pulse h t = 0 ↔ t ∈ h.sites := by
  simpa only [pulse,hs] using h.roots t

theorem recenter (hs : h.total = 0) (n : Three)
    (b : F[X]) (v : ↥h.sites → F[X]) (r j : ℕ) :
    mixAt n.sites b v (r+3) j + h.second * mixAt n.sites b v (r+1) j -
      h.product * mixAt n.sites b v r j = b.coeff j * flux h n r := by
  have hr : Roots h.sites 0 h.second h.product := Three.pulse_roots hs
  have he := SevenSix.identity hr n.sites b v r j
  rw [zero_mul,sub_zero] at he
  exact he

theorem zeroth (P : Inlet u h.sites n.sites b v) (hs : h.total = 0) :
    flux h n 0 = 0 := by
  have he := recenter hs n b v 0 0
  rw [show 0+3 = 3 from rfl,show 0+1 = 1 from rfl,
    P.low (r := 3) (j := 0) (by decide),P.low (r := 1) (j := 0) (by decide),
    P.low (r := 0) (j := 0) (by decide)] at he
  apply mul_left_cancel₀ P.unit
  linear_combination -he

theorem third (P : Inlet u h.sites n.sites b v) (hs : h.total = 0) (j : ℕ) :
    mixAt n.sites b v 3 j = h.product * mixAt n.sites b v 0 j -
      h.second * mixAt n.sites b v 1 j := by
  have he := recenter hs n b v 0 j
  rw [zeroth P hs] at he
  linear_combination he

theorem third_zero (P : Inlet u h.sites n.sites b v) (hs : h.total = 0)
    {j : ℕ} (hj : j ≤ 2) : mixAt n.sites b v 3 j = 0 := by
  rw [third P hs,P.low (r := 0) (j := j) (by omega),P.low (r := 1) (j := j) (by omega),
    mul_zero,mul_zero,sub_zero]

theorem fourth (P : Inlet u h.sites n.sites b v) (hs : h.total = 0)
    {j : ℕ} (hj : j ≤ 1) :
    mixAt n.sites b v 4 j = b.coeff j * flux h n 1 := by
  have he := recenter hs n b v 1 j
  rw [show 1+1 = 2 from rfl,P.low (r := 1) (j := j) (by omega),
    P.low (r := 2) (j := j) (by omega)] at he
  linear_combination he

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
