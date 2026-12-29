module

public import Cyc22PaleySevenFourMeans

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

theorem power_one : r.e1 id = r.power 1 := by
  rw [e1,Five.n1,power,pow_one,id_eq]

theorem power_two :
    2*r.e2 id = r.e1 id*r.power 1-r.power 2 := by
  simp only [e2,e1,power,id_eq]
  linear_combination r.v.n2 + r.x*r.v.n1

theorem power_three :
    3*r.e3 id = r.e2 id*r.power 1-r.e1 id*r.power 2+r.power 3 := by
  simp only [e3,e2,e1,power,id_eq]
  linear_combination r.v.n3 + r.x*r.v.n2

theorem power_four :
    4*r.e4 id = r.e3 id*r.power 1-r.e2 id*r.power 2+r.e1 id*r.power 3-r.power 4 := by
  simp only [e4,e3,e2,e1,power,id_eq]
  linear_combination r.v.n4 + r.x*r.v.n3

theorem first_four (h₁ : r.power 1 = 0) (h₂ : r.power 2 = 8)
    (h₃ : r.power 3 = 0) (h₄ : r.power 4 = 5) :
    r.e1 id = 0 ∧ r.e2 id = 7 ∧ r.e3 id = 0 ∧ r.e4 id = 4 := by
  have a := r.power_one.trans h₁
  have b : r.e2 id = 7 := by
    apply mul_left_cancel₀ (show (2:F) ≠ 0 by decide)
    rw [r.power_two,a,h₁,h₂]; decide
  have c : r.e3 id = 0 := by
    apply mul_left_cancel₀ (show (3:F) ≠ 0 by decide)
    rw [r.power_three,a,b,h₁,h₂,h₃]; decide
  have d : r.e4 id = 4 := by
    apply mul_left_cancel₀ (show (4:F) ≠ 0 by decide)
    rw [r.power_four,a,b,c,h₁,h₂,h₃,h₄]; decide
  exact ⟨a,b,c,d⟩

end Six

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
