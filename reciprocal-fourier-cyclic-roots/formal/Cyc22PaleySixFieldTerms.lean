module

public import Cyc22PaleySixFieldWord

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Positive and negative exponent lists in the original row parity
order after removing only a common nonzero column factor. -/
@[expose] def evenPos (r : F) : List F := [-1,5+r*4,-4+r*5]
/-- Three negative exponents contributing to the even score. -/
@[expose] def evenNeg (r : F) : List F := [1,-5+r*4,4+r*5]
/-- Three positive exponents contributing to the odd score. -/
@[expose] def oddPos (r : F) : List F := [4+r*1,-5+r*2,1+r*6]
/-- Three negative exponents contributing to the odd score. -/
@[expose] def oddNeg (r : F) : List F := [-4+r*1,5+r*2,-1+r*6]

/-- Difference of the positive and negative readings on the even side. -/
@[expose] def evenScore (f : F → ℂ) (r : F) : ℂ := readAt f (evenPos r) - readAt f (evenNeg r)
/-- Difference of the positive and negative readings on the odd side. -/
@[expose] def oddScore (f : F → ℂ) (r : F) : ℂ := readAt f (oddPos r) - readAt f (oddNeg r)

theorem origin (f : F → ℂ) :
    evenScore f 0 + oddScore f 0 = 0 := by
  rw [evenScore,oddScore,
    show evenPos 0 = [10,5,7] by decide,show evenNeg 0 = [1,6,4] by decide,
    show oddPos 0 = [4,6,1] by decide,show oddNeg 0 = [7,5,10] by decide]
  simp only [readAt]
  ring

theorem unit (f : F → ℂ) :
    evenScore f 1 = 0 ∧ oddScore f 1 = 0 := by
  rw [evenScore,oddScore,
    show evenPos 1 = [10,9,1] by decide,show evenNeg 1 = [1,10,9] by decide,
    show oddPos 1 = [5,8,7] by decide,show oddNeg 1 = [8,7,5] by decide]
  simp only [readAt]
  constructor <;> ring

theorem opposite (f : F → ℂ) :
    evenScore f (-1) = 0 ∧ oddScore f (-1) = 0 := by
  rw [evenScore,oddScore,
    show evenPos (-1) = [10,1,2] by decide,show evenNeg (-1) = [1,2,10] by decide,
    show oddPos (-1) = [3,4,6] by decide,show oddNeg (-1) = [6,3,4] by decide]
  simp only [readAt]
  constructor <;> ring

theorem third (f : F → ℂ) :
    evenScore f 3 + oddScore f 3 = 0 := by
  rw [evenScore,oddScore,
    show evenPos 3 = [10,6,0] by decide,show evenNeg 3 = [1,7,8] by decide,
    show oddPos 3 = [7,1,8] by decide,show oddNeg 3 = [10,0,6] by decide]
  simp only [readAt]
  ring

theorem opposite_third (f : F → ℂ) :
    evenScore f (-3) + oddScore f (-3) = 0 := by
  rw [evenScore,oddScore,
    show evenPos (-3) = [10,4,3] by decide,show evenNeg (-3) = [1,5,0] by decide,
    show oddPos (-3) = [1,0,5] by decide,show oddNeg (-3) = [4,10,3] by decide]
  simp only [readAt]
  ring

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
