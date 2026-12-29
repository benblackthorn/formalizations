module

public import Cyc22RestDivision

/-! The two algebraic possibilities differ by reversing the scale. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

theorem solve_three {r w j : F}
    (h : j-24-r^2 = 0 ∧ -4*r-4*w = 0 ∧ 4*r^2-2*r*w-32-2*j = 0) :
    j = 0 ∧ w = -r ∧ (r = -3 ∨ r = 3) := by
  obtain ⟨e₅,e₄,e₃⟩ := h
  have he : w = -r := by
    apply mul_left_cancel₀ (by decide : (4:F) ≠ 0)
    linear_combination -e₄
  rw [he] at e₃
  have hz : (11:F) = 0 := by decide
  have hr : r^2 = 9 := by
    apply mul_left_cancel₀ (by decide : (4:F) ≠ 0)
    linear_combination e₃ + 2*e₅ + 4*hz
  have hh : (r+3)*(r-3) = 0 := by linear_combination hr
  have hj : j = 0 := by linear_combination e₅ + hr + 3*hz
  exact ⟨hj,he,by simpa only [mul_eq_zero,add_eq_zero_iff_eq_neg,sub_eq_zero] using hh⟩

theorem canonical_main {z : F} (h : mainPoly (-3) 3 0 z = 0) : z ∈ more := by
  have hz : (11:F) = 0 := by decide
  have he : z*(z-1)*(z+1)*(z-2)*(z-3)*(z-6) = 0 := by
    unfold mainPoly at h
    linear_combination h + (-z^5+3*z^4-2*z^3-4*z^2+3*z)*hz
  simp only [more,less,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg] at he
  simpa only [or_assoc] using he

theorem choose_orientation {U : Keys} {r w j c : F} (hu : U.card = 6) (hc : c ≠ 0)
    (hh : ∀ z : F, c*z ∈ U → mainPoly r w j z = 0) :
    ∃ d : F, d ≠ 0 ∧ d^2 = c^2 ∧ ∀ z : F, d*z ∈ U → z ∈ more := by
  let S := copy 0 c⁻¹ U
  have hs : S.card = 6 := (copy_card U 0 (inv_ne_zero hc)).trans hu
  have ht (z : F) (hz : z ∈ S) : mainPoly r w j z = 0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    apply hh
    simpa only [zero_add,← mul_assoc,mul_inv_cancel₀ hc,one_mul] using hx
  obtain ⟨hj,hw,hr⟩ := solve_three (three_coefficients hs ht)
  rw [hw,hj] at hh
  rcases hr with h | h
  · rw [h,neg_neg] at hh
    exact ⟨c,hc,rfl,fun z hz => canonical_main (hh z hz)⟩
  · rw [h] at hh
    refine ⟨-c,neg_ne_zero.mpr hc,neg_sq c,?_⟩
    intro z hz
    have hf := hh (-z) (by rw [mul_neg,← neg_mul]; exact hz)
    apply canonical_main
    unfold mainPoly at hf ⊢
    linear_combination hf

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
