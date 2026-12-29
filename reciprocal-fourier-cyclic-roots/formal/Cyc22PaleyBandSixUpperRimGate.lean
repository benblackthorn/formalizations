module

public import Cyc22PaleyBandSixUpperRimRemainder

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Rim

open Tied

/-- Constant B is *determined*, not an independent input.
There are exactly eleven choices of A in each proof below. -/
abbrev CoefficientGate (s : F) := ∀ A : F,
  let B := constantTerm s A
  1+A+B ≠ 0 → stripAt s A B 8 = (0,1,0,0) →
    s = 0 ∧ ((A = 3 ∧ B = 4) ∨ (A = 9 ∧ B = 3))

theorem slice₀ : CoefficientGate 0 := by decide
theorem slice₁ : CoefficientGate 1 := by decide
theorem slice₂ : CoefficientGate 2 := by decide
theorem slice₃ : CoefficientGate 3 := by decide
theorem slice₄ : CoefficientGate 4 := by decide
theorem slice₅ : CoefficientGate 5 := by decide
theorem slice₆ : CoefficientGate 6 := by decide
theorem slice₇ : CoefficientGate 7 := by decide
theorem slice₈ : CoefficientGate 8 := by decide
theorem slice₉ : CoefficientGate 9 := by decide
theorem slice₁₀ : CoefficientGate 10 := by decide

theorem all_gates (s : F) : CoefficientGate s := by
  have h : ∀ x : F, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨
      x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by decide
  rcases h s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice₀
  · exact slice₁
  · exact slice₂
  · exact slice₃
  · exact slice₄
  · exact slice₅
  · exact slice₆
  · exact slice₇
  · exact slice₈
  · exact slice₉
  · exact slice₁₀

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
