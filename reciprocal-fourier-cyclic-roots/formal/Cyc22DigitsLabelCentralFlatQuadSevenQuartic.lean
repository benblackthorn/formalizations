module

public import Cyc22DigitsLabelCentralFlatQuadSevenDifferential

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth Unwind

/-- Half the quadratic moment of a triple. -/
abbrev alpha (m : Triple) := m.q / 2
/-- One third of the cubic moment of a triple. -/
abbrev beta (m : Triple) := m.u / 3

theorem centered_equation {x : Row F} (h : mass x = 0) (z : F) :
    z^4 - alpha (moments x)*z^2 - beta (moments x)*z + (moments x).e =
      ∏ i, (z - x i) := by
  rw [mass,Fin.sum_univ_four] at h
  have he : x 3 = -(x 0+x 1+x 2) := eq_neg_of_add_eq_zero_right h
  have h₂ : (2:F) ≠ 0 := by decide
  have h₃ : (3:F) ≠ 0 := by decide
  simp only [alpha,beta,Fin.sum_univ_four,Fin.prod_univ_four,he]
  field_simp
  ring

theorem slot_four {x : Row F} (h : mass x = 0) (i : Fin 4) :
    x i ^ 4 = alpha (moments x)*x i^2 + beta (moments x)*x i - (moments x).e := by
  have e := centered_equation h (x i)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at e
  linear_combination e

theorem slot_recur {x : Row F} (h : mass x = 0) (n : ℕ) (i : Fin 4) :
    x i ^ (n+4) = alpha (moments x)*x i^(n+2) +
      beta (moments x)*x i^(n+1) - (moments x).e*x i^n := by
  rw [pow_add,slot_four h,pow_add,pow_add,pow_one]
  ring

theorem read_recur {y : Quartet} (h : mass (slots y) = 0) (l : Four ℤ) (n : ℕ) :
    measure4 y l (n+4) = alpha (moments (slots y))*measure4 y l (n+2) +
      beta (moments (slots y))*measure4 y l (n+1) -
      (moments (slots y)).e*measure4 y l n := by
  have a := slot_recur h n 0
  have b := slot_recur h n 1
  have c := slot_recur h n 2
  have d := slot_recur h n 3
  rw [show slots y 0 = y.1 by rfl] at a
  rw [show slots y 1 = y.2 0 by rfl] at b
  rw [show slots y 2 = y.2 1 by rfl] at c
  rw [show slots y 3 = y.2 2 by rfl] at d
  simp only [measure4,a,b,c,d]
  ring

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
