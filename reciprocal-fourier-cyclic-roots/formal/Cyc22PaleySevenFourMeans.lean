module

public import Cyc22PaleySevenFourEquality

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

namespace Six

variable (r : Six)

theorem even_face {q : C22ProjectiveRoot} {t : F} (ht : t ≠ 0)
    (hp : Hits q (r.shift t 1)) (hn : Hits q (r.shift t (-1))) :
    r.power 1 = 0 ∧ r.power 2 = 8 ∧ r.power 3 = 0 ∧ r.power 4 = 5 := by
  have hp₂ := r.equation₂ t 1 ht hp
  have hn₂ := r.equation₂ t (-1) ht hn
  have h₁ : r.power 1 = 0 := by
    apply mul_left_cancel₀ (show (20:F) ≠ 0 by decide)
    linear_combination hp₂ - hn₂
  have h₂ : r.power 2 = 8 := by
    rw [h₁] at hp₂
    have char22 : (22 : F) = 0 := by decide
    linear_combination hp₂ + char22
  have hp₄ := r.equation₄ t 1 ht hp h₁ h₂
  have hn₄ := r.equation₄ t (-1) ht hn h₁ h₂
  have h₃ : r.power 3 = 0 := by
    apply mul_left_cancel₀ (show (4:F) ≠ 0 by decide)
    linear_combination hp₄ - hn₄
  have h₄ : r.power 4 = 5 := by
    rw [h₃] at hp₄
    have char121 : (121 : F) = 0 := by decide
    linear_combination hp₄ + char121
  exact ⟨h₁,h₂,h₃,h₄⟩

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
