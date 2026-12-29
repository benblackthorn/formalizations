module

public import Cyc22RestThird

/-! Order four: compare degrees seven and nine after removing the leading terms. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet

attribute [local instance] primeFact

variable {a b : F} {U V : Keys} (m : Measured a b U V)

theorem Measured.fourth_short : m.g 4 4 = 0 ∧ m.g 4 6 = 7*m.y₂^2 := by
  have hu := m.short.at44
  have hv := m.short.at46
  have h₂ : m.g 2 2 = 0 := m.signs.gauge 2 (by decide)
  rw [h₂,m.low1.2] at hu
  rw [m.second_terms.1,m.low1.1] at hv
  have h : (11:F) = 0 := by decide
  constructor
  · apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    linear_combination hu
  · apply mul_left_cancel₀ (by decide : (5:F) ≠ 0)
    linear_combination hv - 3*m.y₂^2*h

theorem Measured.fourth_long :
    m.f 4 7 = 4*m.y₂^2-3*(4-a^2)*m.x₄ ∧ m.f 4 9 = m.x₄-4*m.y₂^2 := by
  obtain ⟨h₁,h₆,h₄⟩ := m.first_order
  obtain ⟨_,h₇,h₅⟩ := m.second_terms
  have hu := m.long.at47
  have hv := m.long.at49
  rw [h₁,m.second_order.1,h₅,h₄,m.high0.2.2,m.shared_pair.2.1] at hu
  rw [h₁,m.second_order.1,h₇,h₆,m.high0.1] at hv
  have h : (11:F) = 0 := by decide
  constructor
  · apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    linear_combination hu + 32*m.y₂^2*h
  · linear_combination hv + (2*m.y₂^2-m.x₄)*h

theorem Measured.fourth_order :
    (4*a^2+2)*m.x₄ = 2*m.y₂^2 := by
  have hm := m.signs.atOrder4 m.good (A := a^2) rfl m.shared_pair.1
  rw [m.fourth_short.1,m.fourth_short.2,m.fourth_long.1,m.fourth_long.2] at hm
  have h : (11:F) = 0 := by decide
  linear_combination hm + (2*m.x₄+(a^2-6)*m.y₂^2)*h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
