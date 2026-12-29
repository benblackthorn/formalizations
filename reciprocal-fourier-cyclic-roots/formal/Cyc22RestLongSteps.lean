module

public import Cyc22RestLaws

/-! The majority terms required for the four successive comparisons. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

variable {f : Digits} {x₁ x₂ x₃ x₄ x₅ x₆ : F}

theorem LongLaw.at16 (h : LongLaw f x₁ x₂ x₃ x₄ x₅ x₆) :
    5*f 1 6 + x₁*(10*f 0 5) = 0 := by
  have hh := h 0 1 (by decide) (by decide)
  change
    (↑(Nat.factorial 6) : F)*f 1 6 + x₁*((↑(Nat.factorial 5) : F)*f 0 5) +
      x₂*0 + x₃*0 + x₄*0 + x₅*0 + x₆*0 = 0 at hh
  simpa only [show (↑(Nat.factorial 6) : F) = 5 by decide,
      show (↑(Nat.factorial 5) : F) = 10 by decide,
      mul_zero,add_zero] using hh

theorem LongLaw.at26 (h : LongLaw f x₁ x₂ x₃ x₄ x₅ x₆) :
    5*f 2 6 + x₁*(10*f 1 5) + x₂*(2*f 0 4) = 0 := by
  have hh := h 0 2 (by decide) (by decide)
  change
    (↑(Nat.factorial 6) : F)*f 2 6 + x₁*((↑(Nat.factorial 5) : F)*f 1 5) +
      x₂*((↑(Nat.factorial 4) : F)*f 0 4) + x₃*0 + x₄*0 + x₅*0 + x₆*0 = 0 at hh
  simpa only [show (↑(Nat.factorial 6) : F) = 5 by decide,
      show (↑(Nat.factorial 5) : F) = 10 by decide,
      show (↑(Nat.factorial 4) : F) = 2 by decide,
      mul_zero,add_zero] using hh

theorem LongLaw.at27 (h : LongLaw f x₁ x₂ x₃ x₄ x₅ x₆) :
    2*f 2 7 + x₁*(5*f 1 6) + x₂*(10*f 0 5) = 0 := by
  have hh := h 1 2 (by decide) (by decide)
  change
    (↑(Nat.factorial 7) : F)*f 2 7 + x₁*((↑(Nat.factorial 6) : F)*f 1 6) +
      x₂*((↑(Nat.factorial 5) : F)*f 0 5) + x₃*0 + x₄*0 + x₅*0 + x₆*0 = 0 at hh
  simpa only [show (↑(Nat.factorial 7) : F) = 2 by decide,
      show (↑(Nat.factorial 6) : F) = 5 by decide,
      show (↑(Nat.factorial 5) : F) = 10 by decide,
      mul_zero,add_zero] using hh

theorem LongLaw.at36 (h : LongLaw f x₁ x₂ x₃ x₄ x₅ x₆) :
    5*f 3 6 + x₁*(10*f 2 5) + x₂*(2*f 1 4) + x₃*(6*f 0 3) = 0 := by
  have hh := h 0 3 (by decide) (by decide)
  change
    (↑(Nat.factorial 6) : F)*f 3 6 + x₁*((↑(Nat.factorial 5) : F)*f 2 5) +
      x₂*((↑(Nat.factorial 4) : F)*f 1 4) +
      x₃*((↑(Nat.factorial 3) : F)*f 0 3) + x₄*0 + x₅*0 + x₆*0 = 0 at hh
  simpa only [show (↑(Nat.factorial 6) : F) = 5 by decide,
      show (↑(Nat.factorial 5) : F) = 10 by decide,
      show (↑(Nat.factorial 4) : F) = 2 by decide,
      show (↑(Nat.factorial 3) : F) = 6 by decide,
      mul_zero,add_zero] using hh

theorem LongLaw.at38 (h : LongLaw f x₁ x₂ x₃ x₄ x₅ x₆) :
    5*f 3 8 + x₁*(2*f 2 7) + x₂*(5*f 1 6) + x₃*(10*f 0 5) = 0 := by
  have hh := h 2 3 (by decide) (by decide)
  change
    (↑(Nat.factorial 8) : F)*f 3 8 + x₁*((↑(Nat.factorial 7) : F)*f 2 7) +
      x₂*((↑(Nat.factorial 6) : F)*f 1 6) +
      x₃*((↑(Nat.factorial 5) : F)*f 0 5) + x₄*0 + x₅*0 + x₆*0 = 0 at hh
  simpa only [show (↑(Nat.factorial 8) : F) = 5 by decide,
      show (↑(Nat.factorial 7) : F) = 2 by decide,
      show (↑(Nat.factorial 6) : F) = 5 by decide,
      show (↑(Nat.factorial 5) : F) = 10 by decide,
      mul_zero,add_zero] using hh

theorem LongLaw.at47 (h : LongLaw f x₁ x₂ x₃ x₄ x₅ x₆) :
    2*f 4 7 + x₁*(5*f 3 6) + x₂*(10*f 2 5) + x₃*(2*f 1 4) + x₄*(6*f 0 3) = 0 := by
  have hh := h 1 4 (by decide) (by decide)
  change
    (↑(Nat.factorial 7) : F)*f 4 7 + x₁*((↑(Nat.factorial 6) : F)*f 3 6) +
      x₂*((↑(Nat.factorial 5) : F)*f 2 5) +
      x₃*((↑(Nat.factorial 4) : F)*f 1 4) +
      x₄*((↑(Nat.factorial 3) : F)*f 0 3) + x₅*0 + x₆*0 = 0 at hh
  simpa only [show (↑(Nat.factorial 7) : F) = 2 by decide,
      show (↑(Nat.factorial 6) : F) = 5 by decide,
      show (↑(Nat.factorial 5) : F) = 10 by decide,
      show (↑(Nat.factorial 4) : F) = 2 by decide,
      show (↑(Nat.factorial 3) : F) = 6 by decide,
      mul_zero,add_zero] using hh

theorem LongLaw.at49 (h : LongLaw f x₁ x₂ x₃ x₄ x₅ x₆) :
    1*f 4 9 + x₁*(5*f 3 8) + x₂*(2*f 2 7) + x₃*(5*f 1 6) + x₄*(10*f 0 5) = 0 := by
  have hh := h 3 4 (by decide) (by decide)
  change
    (↑(Nat.factorial 9) : F)*f 4 9 + x₁*((↑(Nat.factorial 8) : F)*f 3 8) +
      x₂*((↑(Nat.factorial 7) : F)*f 2 7) +
      x₃*((↑(Nat.factorial 6) : F)*f 1 6) +
      x₄*((↑(Nat.factorial 5) : F)*f 0 5) + x₅*0 + x₆*0 = 0 at hh
  simpa only [show (↑(Nat.factorial 9) : F) = 1 by decide,
      show (↑(Nat.factorial 8) : F) = 5 by decide,
      show (↑(Nat.factorial 7) : F) = 2 by decide,
      show (↑(Nat.factorial 6) : F) = 5 by decide,
      show (↑(Nat.factorial 5) : F) = 10 by decide,
      mul_zero,add_zero] using hh

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
