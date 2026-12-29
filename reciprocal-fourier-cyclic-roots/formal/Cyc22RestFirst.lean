module

public import Cyc22RestLowerDifferences
public import Cyc22RestShortSteps
public import Cyc22RestLongSteps

/-! Order zero fixes the common quadratic; order one kills the sextic trace. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet

attribute [local instance] primeFact

variable {a b : F} {U V : Keys} (m : Measured a b U V)

theorem Measured.low0 : m.g 0 2 = 1 ∧ m.g 0 1 = -(a+b) ∧ m.g 0 0 = a*b := by
  have h₂ : m.g 0 2 = 1 := m.signs.gauge 0 (by decide)
  have ha := (m.signs.shared_zero (j := 0) (by decide) (Or.inl (rfl : a = a))).1
  have hb := (m.signs.shared_zero (j := 0) (by decide) (Or.inr (rfl : b = b))).1
  rw [unfold3,h₂] at ha hb
  have hd : (m.g 0 1+(a+b))*(a-b) = 0 := by linear_combination ha - hb
  have he := (mul_eq_zero.mp hd).resolve_right (sub_ne_zero.mpr m.good.apart)
  have h₁ : m.g 0 1 = -(a+b) := by linear_combination he
  exact ⟨h₂,h₁,by linear_combination ha - a*h₁⟩

theorem Measured.high0 :
    m.f 0 5 = 1 ∧ m.f 0 4 = -(a+b) ∧ m.f 0 3 = 4+a*b := by
  obtain ⟨h₅,h₄,h₃⟩ := m.signs.atOrder0 m.good
  obtain ⟨u,v,w⟩ := m.low0
  exact ⟨(sub_eq_zero.mp h₅).trans u,(sub_eq_zero.mp h₄).trans v,
    by linear_combination h₃ + w + 4*u⟩

theorem Measured.low1 : m.g 1 3 = 0 ∧ m.g 1 1 = 0 := by
  have h₃ := (mul_eq_zero.mp m.short.at13).resolve_left (by decide : (6:F) ≠ 0)
  have h₂ : m.g 1 2 = 0 := m.signs.gauge 1 (by decide)
  have ha := (m.signs.shared_zero (j := 1) (by decide) (Or.inl (rfl : a = a))).1
  have hb := (m.signs.shared_zero (j := 1) (by decide) (Or.inr (rfl : b = b))).1
  rw [unfold4,h₂,h₃] at ha hb
  have hh := linear_coeff (L := m.g 1 1) (M := m.g 1 0) m.good.apart
    (by linear_combination ha) (by linear_combination hb)
  exact ⟨h₃,hh.1⟩

theorem Measured.first_order :
    m.x₁ = 0 ∧ m.f 1 6 = 0 ∧ m.f 1 4 = 0 := by
  obtain ⟨h₆,h₄⟩ := m.signs.atOrder1 m.good
  obtain ⟨u,v⟩ := m.low1
  have e := (sub_eq_zero.mp h₆).trans u
  have hh := m.long.at16
  rw [e,m.high0.1,mul_zero,zero_add,mul_one] at hh
  exact ⟨(mul_eq_zero.mp hh).resolve_right (by decide : (10:F) ≠ 0),e,
    by linear_combination h₄ + v + 4*u⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
