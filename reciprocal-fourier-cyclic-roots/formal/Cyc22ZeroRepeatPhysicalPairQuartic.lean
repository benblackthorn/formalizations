module

import Mathlib.Algebra.Order.Ring.Star
public import Cyc22ZeroRepeatPhysicalPairCubic
public import Cyc22ZeroRepeatExp8Coeff14

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  (OmittedFive level)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem short_difference_fifth (u h : F) :
    (expPoly8 (u-h)-expPoly8 (u+h)).coeff 5 =
      (-2*h)*(u^4/24+u^2*h^2/12+h^4/120) := by
  norm_num [coeff_sub, expPoly8_coeff, Nat.factorial]
  field_simp [show (120 : F) ≠ 0 by decide,
    show (24 : F) ≠ 0 by decide,
    show (12 : F) ≠ 0 by decide]
  ring

private theorem low_product_four (P Q : F[X]) :
    (P*Q).coeff 4 =
      P.coeff 0*Q.coeff 4+P.coeff 1*Q.coeff 3+P.coeff 2*Q.coeff 2+
        P.coeff 3*Q.coeff 1+P.coeff 4*Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

/-- Direct normalized product, not a logarithm calculation. The coefficient
of degree 14 of the same long factor enters here as its exact scalar. -/
theorem centered_pair_quartic
    (z L : Fin 5 → F) (hz : ∑ j, z j = 0) (hL : ∑ j, L j = 0)
    (u h v₄ : F) (h14 : (exp8 z L).det.coeff 14 = centeredLeading z L*v₄) :
    (C (4 : F)*(exp8 z L).det*(expPoly8 (u-h)-expPoly8 (u+h))).coeff 15 =
      (4*centeredLeading z L*(-2*h)) *
        (v₄+(-2)*centeredE3 z*centeredE3 L*u+
          centeredE2 z*centeredE2 L*(u^2/2+h^2/6)+u^4/24+u^2*h^2/12+h^4/120) := by
  let D := expPoly8 (u-h)-expPoly8 (u+h)
  obtain ⟨A,hA⟩ := exp8_det_order z L
  obtain ⟨a0,a1,a2⟩ := centered_actual_coeff_10_11_12 z L hz hL
  have a3 := centered_actual_coeff13 z L hz hL
  have a4 := h14
  rw [hA, coeff_X_pow_mul'] at a0 a1 a2 a3 a4
  norm_num at a0 a1 a2 a3 a4
  obtain ⟨b0,b1,b2,_⟩ := short_difference_first_three u h
  have b5 := short_difference_fifth u h
  have d0 : D.coeff 0 = 0 := b0
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr d0
  have hB' : D = X^1*B := by simpa only [pow_one] using hB
  change D.coeff 1 = _ at b1
  change D.coeff 2 = _ at b2
  change D.coeff 5 = _ at b5
  have b3 := (short_difference_first_three u h).2.2.2
  change D.coeff 3 = _ at b3
  rw [hB', coeff_X_pow_mul'] at b1 b2 b3 b5
  norm_num at b1 b2 b3 b5
  have eq : C (4 : F)*(exp8 z L).det*D = X^11*(C 4*(A*B)) := by
    rw [hA,hB']; ring
  change (C (4 : F)*(exp8 z L).det*D).coeff 15 = _
  rw [eq, coeff_X_pow_mul', ite_eq_left (by decide : 11 ≤ 15)]
  change (C (4 : F)*(A*B)).coeff 4 = _
  rw [coeff_C_mul, low_product_four, a0,a1,a2,a3,a4,b1,b2,b3,b5]
  ring

/-- This is the uncentered degree-fifteen coefficient of the original pair,
with the actual centered long quartic from the five sorted selected minors.
The two readbacks identify the concrete centered row and column listings. -/
theorem actual_original_pair_quartic
    (z : Fin 5 → F) (H : Fin 3 → F) (i j ell s o m oC δ y : F)
    (hz : ∑ k, centeredKeys z o k = 0)
    (hL : ∑ k, centeredKeys (pairedLongLabels H i j) m k = 0)
    (hN : i+j = s-ell) {Zset : Finset K}
    (Zrow : OmittedFive Zset) (cardZ : Zset.card = 5) (eps : K)
    (heps : eps = 1 ∨ eps = -1) (hell : ell ∉ level oC eps)
    (Lcol : OmittedFive ((level oC eps)ᶜ.erase ell))
    (row_read : Zrow.t = centeredKeys z o)
    (col_read : Lcol.t = centeredKeys (pairedLongLabels H i j) m) :
    let Z := centeredKeys z o
    let L := centeredKeys (pairedLongLabels H i j) m
    let g := 200 + o*(∑ k, H k) - δ*s + δ*oC
    let u := g+δ*(ell-oC)
    let h := y*(i-j)
    let w := 4*centeredLeading Z L*(-2*h)
    (expPairMainAfter z H (o+δ+y) (o+δ-y) i j).coeff 15 =
      w*(-Zrow.e4*(ell-oC)^4 + (-2)*centeredE3 Z*centeredE3 L*u +
        centeredE2 Z*centeredE2 L*(u^2/2+h^2/6)+u^4/24+u^2*h^2/12+h^4/120) := by
  have hd := actual_pair_centered_difference16 z H i j ell s o m oC δ y hz hN
  have h14 := actual_centered_long_fourth_coeff Zrow cardZ oC eps ell heps hell Lcol
  rw [row_read,col_read] at h14
  have denom : (∏ j : Fin 5, ((j.val).factorial : F)⁻¹) = (288 : F)⁻¹ := by decide +kernel
  have leading (a b : Fin 5 → F) :
      (288 : F)⁻¹*(vand5 a).det*(vand5 b).det = centeredLeading a b := by
    unfold centeredLeading
    rw [denom]
    ring
  rw [leading] at h14
  exact (coeff_eq_of_dvd_sub hd (by decide : 15 < 16)).trans
    (centered_pair_quartic (centeredKeys z o) (centeredKeys (pairedLongLabels H i j) m)
      hz hL _ _ _ h14)

/-- A common exponential can be removed from the weighted quartic only
after all four earlier, actual normalized coefficients vanish. -/
theorem drop_common_quartic
    (g : F) (w a b c d : Fin 3 → F)
    (h0 : ∑ i, w i = 0) (h1 : ∑ i, w i*a i = 0) (h2 : ∑ i, w i*b i = 0)
    (h3 : ∑ i, w i*c i = 0) :
    (∑ i, w i*(d i+g*c i+g^2/2*b i+g^3/6*a i+g^4/24)) = ∑ i, w i*d i := by
  calc
    _ = (∑ i, w i*d i) + g*(∑ i, w i*c i) + g^2/2*(∑ i, w i*b i) +
      g^3/6*(∑ i, w i*a i) + g^4/24*(∑ i, w i) := by
        simp only [Fin.sum_univ_three]
        ring
    _ = _ := by rw [h0,h1,h2,h3]; ring

/-- Expand the exact short phase in degrees ≤4, tracking every term in g.
Here A,B,D are normalized long grades 2,3,4 of this same pair. -/
theorem quartic_covariance (g a h A B D : F) :
    let q₂ := A+a^2/2+h^2/6
    let q₃ := B+A*a+a^3/6+a*h^2/6
    let q₄ := D+B*a+A*(a^2/2+h^2/6)+a^4/24+a^2*h^2/12+h^4/120
    D+B*(g+a)+A*((g+a)^2/2+h^2/6)+(g+a)^4/24+(g+a)^2*h^2/12+h^4/120
      = q₄+g*q₃+g^2/2*q₂+g^3/6*a+g^4/24 := by
  dsimp
  field_simp [show (2 : F) ≠ 0 by decide,
    show (6 : F) ≠ 0 by decide,
    show (24 : F) ≠ 0 by decide,
    show (12 : F) ≠ 0 by decide,
    show (120 : F) ≠ 0 by decide]
  ring

end RF.CyclicRootRoles.At22.ZeroRepeat
