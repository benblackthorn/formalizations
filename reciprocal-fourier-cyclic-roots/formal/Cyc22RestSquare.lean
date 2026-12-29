module

public import Cyc22RestFourth

/-! Select the common square; recover the actual repeated pair. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet

attribute [local instance] primeFact

variable {a b : F} {U V : Keys} (m : Measured a b U V)

include m

theorem Measured.actual_square : a^2 = 3 := by
  rcases avoid_square m.shared_pair.2.2 m.good.first with ht | ht
  · exact ht
  · have hm := m.fourth_order
    rw [ht,show (4*5+2:F) = 0 by decide,zero_mul] at hm
    exact False.elim ((mul_ne_zero (by decide : (2:F) ≠ 0) (pow_ne_zero 2 m.cubic_live))
      hm.symm)

theorem Measured.cubic_constant : m.y₃ = 0 := by
  have he := m.third_order
  rw [m.actual_square,show (8*3-2:F) = 0 by decide,zero_mul,zero_add] at he
  exact (mul_eq_zero.mp he).resolve_left (by decide : (8-4*3:F) ≠ 0)

theorem Measured.quartic : m.x₄ = 8*m.y₂^2 := by
  have he := m.fourth_order
  rw [m.actual_square,show (4*3+2:F) = 3 by decide] at he
  have h : (11:F) = 0 := by decide
  apply mul_left_cancel₀ (by decide : (3:F) ≠ 0)
  linear_combination he - 2*m.y₂^2*h

theorem Measured.repeated_pair : ({a,b} : Keys) = doubled := by
  have ht : (a-5)*(a+5) = 0 := by
    calc
      _ = a^2-5^2 := by ring
      _ = 0 := by rw [m.actual_square]; decide
  rw [m.second_order.2]
  rcases mul_eq_zero.mp ht with hp | hn
  · rw [sub_eq_zero.mp hp]; rfl
  · rw [add_eq_zero_iff_eq_neg.mp hn,neg_neg]
    ext x
    simp [doubled,or_comm]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
