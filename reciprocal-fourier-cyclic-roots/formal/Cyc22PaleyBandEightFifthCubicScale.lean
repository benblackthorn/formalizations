module

import Cyc22RestNonsquare
import Cyc22SixSingleCubic
public import Cyc22PaleyBandEightFifthWeighted

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → power_ten
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming second_difference → curve_zero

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

variable {p b x : F} {h : Three}

theorem cubic_ten (hx : x ≠ 0) (h : x^3+p*x-b=0) :
    0*x^3+(p^4-3*b^2*p)*x^2+(b^3-4*b*p^3)*x+(3*b^2*p^2-1) = 0 := by
  linear_combination power_ten hx -
    (x^7-p*x^5+b*x^4+p^2*x^3-2*p*b*x^2+(b^2-p^3)*x+3*p^2*b)*h

theorem Three.square (hs : h.total = 0) (hb : h.product ≠ 0) :
    h.product^2 = 4*h.second^3 := by
  have ht (t : F) (hw : t ∈ h.sites) : t^3+h.second*t-h.product=0 := by
    simpa only [cubic,hs,zero_mul,sub_zero] using (h.roots t).mpr hw
  have hn (t : F) (hw : t ∈ h.sites) : t ≠ 0 := by
    intro he
    have hv := ht t hw
    rw [he] at hv
    apply hb
    linear_combination -hv
  have ha := h.mem.mpr (Or.inl rfl : h.a=h.a ∨ h.a=h.b ∨ h.a=h.c)
  have he : h.b ∈ h.sites := h.mem.mpr (.inr (.inl rfl))
  have hc : h.c ∈ h.sites := h.mem.mpr (.inr (.inr rfl))
  have hv := curve_zero h.ab h.ac h.bc
    (cubic_ten (hn _ ha) (ht _ ha)) (cubic_ten (hn _ he) (ht _ he))
    (cubic_ten (hn _ hc) (ht _ hc))
  have hf : h.second^3-3*h.product^2=0 := by
    apply mul_left_cancel₀ (h.nonzero hs)
    linear_combination hv
  have char11 : (11 : F) = 0 := by decide
  linear_combination -4*hf - h.product^2*char11

theorem Three.scale (hs : h.total = 0) (hb : h.product ≠ 0) :
    ∃ t : F, t ≠ 0 ∧ h.second = t^2 ∧ h.product = 2*t^3 := by
  have hp := h.nonzero hs
  have hu := mul_ne_zero (show (2:F) ≠ 0 by decide) hp
  let t := h.product/(2*h.second)
  have he : t*(2*h.second) = h.product := div_mul_cancel₀ _ hu
  have ht : t ≠ 0 := div_ne_zero hb hu
  have hq : h.second = t^2 := by
    have hg := Three.square hs hb
    rw [← he] at hg
    apply mul_left_cancel₀ (mul_ne_zero (show (4:F) ≠ 0 by decide) (pow_ne_zero 2 hp))
    linear_combination -hg
  exact ⟨t,ht,hq,by rw [← he,hq]; ring⟩

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
