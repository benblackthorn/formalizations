module

public import Cyc22PaleySixFieldShift

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField.Five

/-- Neither equation alone determines the common centre. -/
theorem centred (r : Five) {q : C22ProjectiveRoot} {h : F} (hh : h ≠ 0)
    (hp : r.hit q h 1) (hm : r.hit q h (-1)) :
    r.power 1 = 0 ∧ r.power 2 = -2 ∧ r.power 3 = 0 ∧ r.power 4 = -1 := by
  have hl := r.low_equation h 1 hh hp
  have hr := r.low_equation h (-1) hh hm
  have h₁ : r.power 1 = 0 := by
    apply mul_left_cancel₀ (show (16 : F) ≠ 0 by decide)
    linear_combination hl - hr
  have h₂ : r.power 2 = -2 := by
    rw [h₁] at hl
    calc
      r.power 2 = 20 := by linear_combination hl
      _ = -2 := by decide
  have hu := r.high_equation h 1 hh hp h₁ h₂
  have hv := r.high_equation h (-1) hh hm h₁ h₂
  have h₃ : r.power 3 = 0 := by
    apply mul_left_cancel₀ (show (12 : F) ≠ 0 by decide)
    linear_combination hv - hu
  have h₄ : r.power 4 = -1 := by
    rw [h₃] at hu
    calc
      r.power 4 = -628 := by linear_combination -hu
      _ = -1 := by decide
  exact ⟨h₁,h₂,h₃,h₄⟩

end SixField.Five

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
