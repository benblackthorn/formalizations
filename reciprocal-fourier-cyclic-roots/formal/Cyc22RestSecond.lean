module

public import Cyc22RestFirst

/-! Order two forces opposite common labels, without first fixing their square. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_three → three_points

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet

attribute [local instance] primeFact

variable {a b : F} {U V : Keys} (m : Measured a b U V)

theorem Measured.cubic_live : m.y₂ ≠ 0 := by
  intro he
  have hs (z : F) (hz : z ∈ V) : z^3 = -m.y₃ := by
    rw [m.small z hz,he,zero_mul,zero_mul,sub_zero,zero_add]
  have back (x : F) : (x^3)^7 = x := by
    by_cases h : x = 0
    · simp [h]
    · exact undo_cube h
  obtain ⟨x,y,z,hn,_,_,ht⟩ := three_points m.three
  have hx := hs x (by rw [ht]; simp)
  have hy := hs y (by rw [ht]; simp)
  exact hn ((back x).symm.trans ((congrArg (fun t : F => t^7) (hx.trans hy.symm)).trans
    (back y)))

theorem Measured.second_terms :
    m.g 2 4 = -m.y₂ ∧ m.f 2 7 = -m.y₂ ∧ m.f 2 5 = -4*m.y₂ := by
  have ht := m.short.at24
  rw [m.low0.1] at ht
  have h₂ : m.g 2 2 = 0 := m.signs.gauge 2 (by decide)
  have h : m.g 2 4 = -m.y₂ := by
    apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
    linear_combination ht
  obtain ⟨e₁,_,e₂⟩ := m.signs.atOrder2 m.good
  exact ⟨h,(sub_eq_zero.mp e₁).trans h,by linear_combination e₂ + h₂ + 4*h⟩

theorem Measured.second_order : m.x₂ = 9*m.y₂ ∧ b = -a := by
  obtain ⟨hf,hv,_⟩ := m.high0
  obtain ⟨_,h₂,_⟩ := m.second_terms
  have e₁ := m.long.at27
  rw [m.first_order.1,hf,h₂] at e₁
  have hz : (11:F) = 0 := by decide
  have hr : m.x₂ = 9*m.y₂ := by
    linear_combination -e₁ + (m.x₂-m.y₂)*hz
  have e₂ := m.long.at26
  have e₃ := m.short.at23
  have e₄ := (m.signs.atOrder2 m.good).2.1
  rw [m.first_order.1,hr,hv] at e₂
  rw [m.low0.2.1] at e₃
  have hh : (103:F)*(a+b)*m.y₂ = 0 := by
    linear_combination 5*e₃ - 6*e₂ + 30*e₄
  have hs := (mul_eq_zero.mp hh).resolve_right m.cubic_live
  have h := (mul_eq_zero.mp hs).resolve_left (by decide : (103:F) ≠ 0)
  exact ⟨hr,by linear_combination h⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
