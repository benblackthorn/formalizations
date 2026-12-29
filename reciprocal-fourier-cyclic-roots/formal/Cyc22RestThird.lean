module

public import Cyc22RestSecond
public import Cyc22RestUpperDifferences

/-! Order three: the constant quotient of the difference by the signed octic. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet

attribute [local instance] primeFact

variable {a b : F} {U V : Keys} (m : Measured a b U V)

include m

theorem Measured.shared_pair : b^2 = a^2 ∧ a*b = -a^2 ∧ a ≠ 0 := by
  have he := m.second_order.2
  refine ⟨by rw [he,neg_sq], by rw [he,mul_neg,sq],?_⟩
  intro h
  exact m.good.apart (by rw [he,h,neg_zero])

theorem Measured.third_short : m.g 3 3 = 2*a^2*m.y₃ ∧ m.g 3 5 = 2*m.y₃ := by
  have hu := m.short.at33
  have hv := m.short.at35
  rw [m.low1.2,m.low0.2.2,m.shared_pair.2.1] at hu
  rw [m.low1.1,m.low0.1] at hv
  have h : (11:F) = 0 := by decide
  constructor
  · apply mul_left_cancel₀ (by decide : (6:F) ≠ 0)
    linear_combination hu - a^2*m.y₃*h
  · linear_combination -hv + m.g 3 5*h

theorem Measured.third_long : m.f 3 6 = (4-a^2)*m.x₃ ∧ m.f 3 8 = 9*m.x₃ := by
  obtain ⟨hx,h₆,h₄⟩ := m.first_order
  have hu := m.long.at36
  have hv := m.long.at38
  rw [hx,h₄,m.high0.2.2,m.shared_pair.2.1] at hu
  rw [hx,h₆,m.high0.1] at hv
  have h : (11:F) = 0 := by decide
  constructor
  · apply mul_left_cancel₀ (by decide : (5:F) ≠ 0)
    linear_combination hu - (4-a^2)*m.x₃*h
  · apply mul_left_cancel₀ (by decide : (5:F) ≠ 0)
    linear_combination hv - 5*m.x₃*h

theorem Measured.third_order :
    (8*a^2-2)*m.x₃ + (8-4*a^2)*m.y₃ = 0 := by
  have hm := m.signs.atOrder3 m.good (A := a^2) rfl m.shared_pair.1
  rw [m.third_short.1,m.third_short.2,m.third_long.1,m.third_long.2] at hm
  have h : (11:F) = 0 := by decide
  linear_combination hm + 6*m.x₃*h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
