module

public import Cyc22PaleyBandEightHighAmplitude

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open Polynomial IntegralJet

open BandSeven.Parity

/-- Only r+j≤6 is needed. The signs come from x⁴ + Q x² + B x + R
once the sum of the four missing frequencies has been forced to zero. -/
theorem factors (p : Panel) (u : IntegralDual p.points) :
    amp u 3 1 = 3*p.total ∧ amp u 2 2 = -qa p ∧ amp u 1 3 = 6*(-qb p) ∧
    (p.total = 0 → amp u 3 2 = 5*(-qa p) ∧ amp u 3 3 = qb p) := by
  have ht (r j : ℕ) (hr : r < 4) (hj : r+j < 11) :
      amp u r j = (r.factorial:F)/(r+j).factorial * slot u r (r+j) :=
    amp_eq (by rw [p.card]; exact hr) hj
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four_slots p u
  refine ⟨?_,?_,?_,?_⟩
  · rw [ht 3 1 (by decide) (by decide),show 3+1 = 4 from rfl,h₁]
    exact congrArg (· * p.total) (by apply (div_eq_iff _).mpr <;> decide)
  · rw [ht 2 2 (by decide) (by decide),show 2+2 = 4 from rfl,h₂,
      show ((2:ℕ).factorial:F)/(4:ℕ).factorial = 1 by
        apply (div_eq_iff _).mpr <;> decide,one_mul]
  · rw [ht 1 3 (by decide) (by decide),show 1+3 = 4 from rfl,h₃]
    exact congrArg (· * (-qb p)) (by apply (div_eq_iff _).mpr <;> decide)
  · intro he
    obtain ⟨h₅,h₆⟩ := h₄ he
    constructor
    · rw [ht 3 2 (by decide) (by decide),show 3+2 = 5 from rfl,h₅]
      exact congrArg (· * (-qa p)) (by apply (div_eq_iff _).mpr <;> decide)
    · rw [ht 3 3 (by decide) (by decide),show 3+3 = 6 from rfl,h₆,
        show ((3:ℕ).factorial:F)/(6:ℕ).factorial = -1 by
          apply (div_eq_iff _).mpr <;> decide]
      ring

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
