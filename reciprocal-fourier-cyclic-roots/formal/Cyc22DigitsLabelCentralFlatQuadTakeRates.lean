module

public import Cyc22DigitsLabelCentralFlatQuadCenterRates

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

theorem same_first {i : Fin 5} (ht : Tested q y t (flags i)) : first4 t = first4 y := by
  obtain ⟨ha,hb⟩ := mean_coeffs i
  have he := solve_rate (r := 1) (mean_rate ht) ha (by rw [one_mul]; exact hb)
  rwa [one_mul] at he

theorem force_second {i : Fin 5} (ht : Tested q y t (flags i))
    (hy : first4 y = 0) (hi : i ≠ 2) :
    second4 t = ratioQ i * second4 y := by
  have hh := radius_coeffs i hi
  exact solve_rate (radius_rate ht hy ((same_first ht).trans hy)) hh.1 hh.2

theorem force_third {i : Fin 5} (ht : Tested q y t (flags i))
    (hy : first4 y = 0) (hi : i ≠ 2) :
    third4 t = ratioU i * third4 y := by
  have hh := cubic_coeffs i hi
  exact solve_rate (cubic_rate ht hy ((same_first ht).trans hy)) hh.1 hh.2

theorem false_wall (ht : Tested q y t (flags 2)) (hy : first4 y = 0) :
    second4 y = 0 := by
  have he := radius_rate ht hy ((same_first ht).trans hy)
  rw [radius_wall.2,mul_zero,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_right radius_wall.1

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
