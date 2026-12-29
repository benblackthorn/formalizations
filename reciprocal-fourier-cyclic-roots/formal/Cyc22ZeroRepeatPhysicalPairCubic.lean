module

public import Cyc22ZeroRepeatPhysicalPairGrade13

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem short_difference_fourth (u h : F) :
    (expPoly8 (u-h)-expPoly8 (u+h)).coeff 4 =
      (-2*h)*(u^3/6+u*h^2/6) := by
  norm_num [coeff_sub, expPoly8_coeff, Nat.factorial]
  have h6 : (6 : F)⁻¹ = 4 * (24 : F)⁻¹ := by decide +kernel
  simp only [div_eq_mul_inv, h6]
  ring

theorem low_product_three (P Q : F[X]) :
    (P*Q).coeff 3 =
      P.coeff 0*Q.coeff 3+P.coeff 1*Q.coeff 2+P.coeff 2*Q.coeff 1+P.coeff 3*Q.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

/-- The true normalized cubic of one centered long determinant multiplied by
its phased short bracket; the exact absolute degree is fourteen. -/
theorem centered_pair_cubic
    (z L : Fin 5 → F) (hz : ∑ j, z j = 0) (hL : ∑ j, L j = 0) (u h : F) :
    let J := centeredLeading z L
    (C (4 : F)*(exp8 z L).det*(expPoly8 (u-h)-expPoly8 (u+h))).coeff 14 =
      (4*J*(-2*h)) *
        ((-2)*centeredE3 z*centeredE3 L + centeredE2 z*centeredE2 L*u +
          u^3/6 + u*h^2/6) := by
  dsimp
  let D := expPoly8 (u-h)-expPoly8 (u+h)
  obtain ⟨A,hA⟩ := exp8_det_order z L
  obtain ⟨a0,a1,a2⟩ := centered_actual_coeff_10_11_12 z L hz hL
  have a3 := centered_actual_coeff13 z L hz hL
  rw [hA, coeff_X_pow_mul'] at a0 a1 a2 a3
  norm_num at a0 a1 a2 a3
  obtain ⟨b0,b1,b2,b3⟩ := short_difference_first_three u h
  have b4 := short_difference_fourth u h
  have d0 : D.coeff 0 = 0 := b0
  obtain ⟨B,hB⟩ := X_dvd_iff.mpr d0
  have hB' : D = X^1*B := by simpa only [pow_one] using hB
  change D.coeff 1 = _ at b1
  change D.coeff 2 = _ at b2
  change D.coeff 3 = _ at b3
  change D.coeff 4 = _ at b4
  rw [hB', coeff_X_pow_mul'] at b1 b2 b3 b4
  norm_num at b1 b2 b3 b4
  have eq : C (4 : F)*(exp8 z L).det*D = X^11*(C 4*(A*B)) := by
    rw [hA,hB']; ring
  change (C (4 : F)*(exp8 z L).det*D).coeff 14 = _
  rw [eq, coeff_X_pow_mul', ite_eq_left (by decide : 11 ≤ 14)]
  change (C (4 : F)*(A*B)).coeff 3 = _
  rw [coeff_C_mul, low_product_three, a0,a1,a2,a3,b1,b2,b3,b4]
  ring

/-- Degree fourteen of one actual original ordered H/i/j pair. The common
g retains the omitted-column translation δ·oC explicitly. -/
theorem actual_original_pair_cubic
    (z : Fin 5 → F) (H : Fin 3 → F) (i j ell s o m oC δ y : F)
    (hz : ∑ k, centeredKeys z o k = 0)
    (hL : ∑ k, centeredKeys (pairedLongLabels H i j) m k = 0)
    (hN : i+j = s-ell) :
    let Z := centeredKeys z o
    let L := centeredKeys (pairedLongLabels H i j) m
    let g := 200 + o*(∑ k, H k) - δ*s + δ*oC
    let u := g+δ*(ell-oC)
    let h := y*(i-j)
    let w := 4*centeredLeading Z L*(-2*h)
    (expPairMainAfter z H (o+δ+y) (o+δ-y) i j).coeff 14 =
      w*((-2)*centeredE3 Z*centeredE3 L + centeredE2 Z*centeredE2 L*u +
        u^3/6+u*h^2/6) := by
  have hd := actual_pair_centered_difference15 z H i j ell s o m oC δ y hz hN
  exact (coeff_eq_of_dvd_sub hd (by decide : 14 < 15)).trans
    (centered_pair_cubic (centeredKeys z o) (centeredKeys (pairedLongLabels H i j) m)
      hz hL (200 + o*(∑ k, H k) - δ*s + δ*oC+δ*(ell-oC)) (y*(i-j)))

/-- Actual lower grades are exactly the hypotheses needed to remove a common
phase in degree 3; no individual coefficient identity is asserted. -/
theorem drop_common_cubic
    (g : F) (w a b c : Fin 3 → F)
    (h0 : ∑ i, w i = 0) (h1 : ∑ i, w i*a i = 0) (h2 : ∑ i, w i*b i = 0) :
    (∑ i, w i*(c i+g*b i+g^2/2*a i+g^3/6)) = ∑ i, w i*c i := by
  calc
    _ = (∑ i, w i*c i) + g*(∑ i, w i*b i) +
      g^2/2*(∑ i, w i*a i) + g^3/6*(∑ i, w i) := by
        simp only [Fin.sum_univ_three]
        ring
    _ = _ := by rw [h0,h1,h2]; ring

end RF.CyclicRootRoles.At22.ZeroRepeat
