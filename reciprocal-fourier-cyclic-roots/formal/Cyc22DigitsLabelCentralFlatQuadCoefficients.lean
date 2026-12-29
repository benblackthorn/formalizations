module

public import Cyc22DigitsLabelCentralFlatQuadNumerator

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

/-- Three-entry correction with final value three times the first quartet sum. -/
abbrev tilt1 (y : Quartet) : TripleJets.Labels := ![0,0,3*first4 y]
/-- Correction vector with coordinates zero, minus one and six. -/
abbrev tilt2 : TripleJets.Labels := ![0,-1,6]
/-- Correction vector with coordinates six, nine and ten. -/
abbrev tilt3 : TripleJets.Labels := ![6,9,10]

theorem first_coeff (hy : Separated y) (i : Fin 3) : coeff4 y i 1 = tilt1 y i := by
  fin_cases i
  · change measure4 y (instrument y 0) 2 / _ = 0
    rw [(first_moments hy).2.2.1,zero_div]
  · change measure4 y (instrument y 1) 3 / _ = 0
    rw [(second_moments hy).2.2.2,zero_div]
  change measure4 y (instrument y 2) 4 / ((4 : ℕ).factorial : F) = 3*first4 y
  rw [(fourth_moments hy).2.2,mul_div_assoc,show (6 : F)/((4 : ℕ).factorial : F) = 3
    by apply (div_eq_iff _).mpr <;> decide,mul_comm]

theorem second_coeff (hy : Separated y) (hs : first4 y = 0) (i : Fin 3) :
    coeff4 y i 2 = second4 y * tilt2 i := by
  fin_cases i
  · change measure4 y (instrument y 0) 3 / _ = second4 y * 0
    rw [(first_moments hy).2.2.2,zero_div,mul_zero]
  · change measure4 y (instrument y 1) 4 / ((4 : ℕ).factorial : F) = second4 y * -1
    rw [(fourth_moments hy).2.1,neg_mul,neg_div,mul_div_assoc,
      show (2 : F)/((4 : ℕ).factorial : F) = 1 by
        apply (div_eq_iff _).mpr <;> decide,mul_neg]
  change measure4 y (instrument y 2) 5 / ((5 : ℕ).factorial : F) = second4 y * 6
  rw [(centered_moments hy hs).2.1,neg_mul,neg_div,mul_div_assoc,← mul_neg,
    show -((6 : F)/((5 : ℕ).factorial : F)) = 6 by
      rw [← neg_div]; apply (div_eq_iff _).mpr <;> decide]

theorem third_coeff (hy : Separated y) (hs : first4 y = 0) (i : Fin 3) :
    coeff4 y i 3 = third4 y * tilt3 i := by
  fin_cases i
  · change measure4 y (instrument y 0) 4 / ((4 : ℕ).factorial : F) = third4 y * 6
    rw [(fourth_moments hy).1,div_eq_mul_inv,show ((4 : ℕ).factorial : F)⁻¹ = 6 by
      rw [← one_div]; apply (div_eq_iff _).mpr <;> decide]
  · change measure4 y (instrument y 1) 5 / ((5 : ℕ).factorial : F) = third4 y * 9
    rw [(centered_moments hy hs).1,mul_div_assoc,
      show (2 : F)/((5 : ℕ).factorial : F) = 9 by
        apply (div_eq_iff _).mpr <;> decide]
  change measure4 y (instrument y 2) 6 / ((6 : ℕ).factorial : F) = third4 y * 10
  rw [(centered_moments hy hs).2.2,mul_div_assoc,
    show (6 : F)/((6 : ℕ).factorial : F) = 10 by
      apply (div_eq_iff _).mpr <;> decide]

theorem quiet_first (hy : Separated y) (hs : first4 y = 0) (i : Fin 3) :
    coeff4 y i 1 = 0 := by
  rw [first_coeff hy]
  fin_cases i <;> simp [tilt1,hs]

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
