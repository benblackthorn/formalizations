module

public import Cyc22RestLaws

/-! The minority terms required for the four successive comparisons. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {g : Digits} {y₂ y₃ : F}

theorem ShortLaw.at13 (h : ShortLaw g y₂ y₃) :
    6*g 1 3 = 0 := by
  have hh := h 0 1 (by decide) (by decide)
  change
    (↑(Nat.factorial 3) : F)*g 1 3 + y₂*0 + y₃*0 = 0 at hh
  simpa only [show (↑(Nat.factorial 3) : F) = 6 by decide,
      mul_zero,add_zero] using hh

theorem ShortLaw.at23 (h : ShortLaw g y₂ y₃) :
    6*g 2 3 + y₂*(1*g 0 1) = 0 := by
  have hh := h 0 2 (by decide) (by decide)
  change
    (↑(Nat.factorial 3) : F)*g 2 3 + y₂*((↑(Nat.factorial 1) : F)*g 0 1) +
      y₃*0 = 0 at hh
  simpa only [show (↑(Nat.factorial 3) : F) = 6 by decide,
      show (↑(Nat.factorial 1) : F) = 1 by decide,
      mul_zero,add_zero] using hh

theorem ShortLaw.at24 (h : ShortLaw g y₂ y₃) :
    2*g 2 4 + y₂*(2*g 0 2) = 0 := by
  have hh := h 1 2 (by decide) (by decide)
  change
    (↑(Nat.factorial 4) : F)*g 2 4 + y₂*((↑(Nat.factorial 2) : F)*g 0 2) +
      y₃*0 = 0 at hh
  simpa only [show (↑(Nat.factorial 4) : F) = 2 by decide,
      show (↑(Nat.factorial 2) : F) = 2 by decide,
      mul_zero,add_zero] using hh

theorem ShortLaw.at33 (h : ShortLaw g y₂ y₃) :
    6*g 3 3 + y₂*(1*g 1 1) + y₃*(1*g 0 0) = 0 := by
  have hh := h 0 3 (by decide) (by decide)
  change
    (↑(Nat.factorial 3) : F)*g 3 3 + y₂*((↑(Nat.factorial 1) : F)*g 1 1) +
      y₃*((↑(Nat.factorial 0) : F)*g 0 0) = 0 at hh
  simpa only [show (↑(Nat.factorial 3) : F) = 6 by decide,
      show (↑(Nat.factorial 1) : F) = 1 by decide,
      show (↑(Nat.factorial 0) : F) = 1 by decide,
      mul_zero,add_zero] using hh

theorem ShortLaw.at35 (h : ShortLaw g y₂ y₃) :
    10*g 3 5 + y₂*(6*g 1 3) + y₃*(2*g 0 2) = 0 := by
  have hh := h 2 3 (by decide) (by decide)
  change
    (↑(Nat.factorial 5) : F)*g 3 5 + y₂*((↑(Nat.factorial 3) : F)*g 1 3) +
      y₃*((↑(Nat.factorial 2) : F)*g 0 2) = 0 at hh
  simpa only [show (↑(Nat.factorial 5) : F) = 10 by decide,
      show (↑(Nat.factorial 3) : F) = 6 by decide,
      show (↑(Nat.factorial 2) : F) = 2 by decide,
      mul_zero,add_zero] using hh

theorem ShortLaw.at44 (h : ShortLaw g y₂ y₃) :
    2*g 4 4 + y₂*(2*g 2 2) + y₃*(1*g 1 1) = 0 := by
  have hh := h 1 4 (by decide) (by decide)
  change
    (↑(Nat.factorial 4) : F)*g 4 4 + y₂*((↑(Nat.factorial 2) : F)*g 2 2) +
      y₃*((↑(Nat.factorial 1) : F)*g 1 1) = 0 at hh
  simpa only [show (↑(Nat.factorial 4) : F) = 2 by decide,
      show (↑(Nat.factorial 2) : F) = 2 by decide,
      show (↑(Nat.factorial 1) : F) = 1 by decide,
      mul_zero,add_zero] using hh

theorem ShortLaw.at46 (h : ShortLaw g y₂ y₃) :
    5*g 4 6 + y₂*(2*g 2 4) + y₃*(6*g 1 3) = 0 := by
  have hh := h 3 4 (by decide) (by decide)
  change
    (↑(Nat.factorial 6) : F)*g 4 6 + y₂*((↑(Nat.factorial 4) : F)*g 2 4) +
      y₃*((↑(Nat.factorial 3) : F)*g 1 3) = 0 at hh
  simpa only [show (↑(Nat.factorial 6) : F) = 5 by decide,
      show (↑(Nat.factorial 4) : F) = 2 by decide,
      show (↑(Nat.factorial 3) : F) = 6 by decide,
      mul_zero,add_zero] using hh

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
