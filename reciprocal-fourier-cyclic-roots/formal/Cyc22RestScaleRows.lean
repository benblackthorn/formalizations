module

public import Cyc22RestOrientation

/-! Use an actual nonzero label of the centered minority, then scale both rows. -/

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

theorem Measured.little_scale : ∃ c : F, c ∈ V ∧ c ≠ 0 ∧ m.y₂ = -c^2 := by
  obtain ⟨x,y,z,hxy,_,_,he⟩ := three_points m.three
  have hc : ∃ c : F, c ∈ V ∧ c ≠ 0 := by
    by_cases h : x = 0
    · exact ⟨y,by rw [he]; simp,fun hy => hxy (h.trans hy.symm)⟩
    · exact ⟨x,by rw [he]; simp,h⟩
  obtain ⟨c,hc,hn⟩ := hc
  have hs := m.small c hc
  rw [m.cubic_constant] at hs
  refine ⟨c,hc,hn,?_⟩
  apply mul_right_cancel₀ hn
  linear_combination hs

theorem Measured.main_at {c : F} (hy : m.y₂ = -c^2) (z : F) (hz : z ∈ U) :
    z^6 + 2*c^2*z^4 + m.x₃*z^3 + 8*c^4*z^2 + m.x₅*z + m.x₆ = 0 := by
  have he := m.large z hz
  rw [m.first_order.1,m.second_order.1,m.quartic,hy] at he
  have h : (11:F) = 0 := by decide
  linear_combination he + c^2*z^4*h

theorem Measured.scale_main {c : F} (hc : c ≠ 0) (hy : m.y₂ = -c^2) :
    ∃ r w j : F, ∀ z : F, c*z ∈ U → mainPoly r w j z = 0 := by
  let r := m.x₃/c^3
  let w := m.x₅/c^5
  let j := m.x₆/c^6
  have hr : r*c^3 = m.x₃ := div_mul_cancel₀ _ (pow_ne_zero _ hc)
  have hw : w*c^5 = m.x₅ := div_mul_cancel₀ _ (pow_ne_zero _ hc)
  have hj : j*c^6 = m.x₆ := div_mul_cancel₀ _ (pow_ne_zero _ hc)
  refine ⟨r,w,j,?_⟩
  intro z hz
  refine (mul_eq_zero.mp (show c^6*mainPoly r w j z = 0 from ?_)).resolve_left
    (pow_ne_zero _ hc)
  calc
    _ = (c*z)^6 + 2*c^2*(c*z)^4 + (r*c^3)*(c*z)^3 +
        8*c^4*(c*z)^2 + (w*c^5)*(c*z) + j*c^6 := by unfold mainPoly; ring
    _ = 0 := by rw [hr,hw,hj]; exact m.main_at hy _ hz

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
