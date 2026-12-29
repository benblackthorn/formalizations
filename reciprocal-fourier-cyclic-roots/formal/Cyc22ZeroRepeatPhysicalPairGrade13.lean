module

public import Cyc22ZeroRepeatActualLowCoefficients

import Mathlib.Algebra.Polynomial.Div

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem low_product (P Q : F[X]) :
    (P*Q).coeff 0 = P.coeff 0*Q.coeff 0 ∧
    (P*Q).coeff 1 = P.coeff 0*Q.coeff 1+P.coeff 1*Q.coeff 0 ∧
    (P*Q).coeff 2 = P.coeff 0*Q.coeff 2+P.coeff 1*Q.coeff 1+P.coeff 2*Q.coeff 0 := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ]
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ]

private theorem coeff_shift (p : F[X]) (n d : ℕ) (h : n ≤ d) :
    (X^n*p).coeff d = p.coeff (d-n) := by
  rw [coeff_X_pow_mul', ite_eq_left h]

/-- Degree 11, 12, and 13 of the centered long times the signed physical
short bracket. The factor of four from the two original short columns stays. -/
theorem centered_pair_grades
    (z L : Fin 5 → F) (hz : ∑ j, z j = 0) (hL : ∑ j, L j = 0) (u h : F) :
    let J := centeredLeading z L
    let D := expPoly8 (u-h) - expPoly8 (u+h)
    let P := C (4 : F) * (exp8 z L).det * D
    P.coeff 11 = 4*J*(-2*h) ∧
    P.coeff 12 = (4*J*(-2*h))*u ∧
    P.coeff 13 = (4*J*(-2*h))*(centeredE2 z*centeredE2 L+u^2/2+h^2/6) := by
  dsimp
  let D := expPoly8 (u-h) - expPoly8 (u+h)
  obtain ⟨C₀,hC⟩ := exp8_det_order z L
  obtain ⟨c10,c11,c12⟩ := centered_actual_coeff_10_11_12 z L hz hL
  rw [hC, coeff_shift C₀ 10 10 (by decide)] at c10
  rw [hC, coeff_shift C₀ 10 11 (by decide)] at c11
  rw [hC, coeff_shift C₀ 10 12 (by decide)] at c12
  change C₀.coeff 0 = centeredLeading z L at c10
  change C₀.coeff 1 = 0 at c11
  change C₀.coeff 2 = centeredLeading z L*centeredE2 z*centeredE2 L at c12
  obtain ⟨d0,d1,d2,d3⟩ := short_difference_first_three u h
  change D.coeff 0 = 0 at d0
  change D.coeff 1 = -2*h at d1
  change D.coeff 2 = (-2*h)*u at d2
  change D.coeff 3 = (-2*h)*(u^2/2+h^2/6) at d3
  obtain ⟨Q,hQ⟩ := X_dvd_iff.mpr d0
  have hQ' : D = X^1*Q := by simpa only [pow_one] using hQ
  rw [hQ', coeff_shift Q 1 1 (by decide)] at d1
  rw [hQ', coeff_shift Q 1 2 (by decide)] at d2
  rw [hQ', coeff_shift Q 1 3 (by decide)] at d3
  change Q.coeff 0 = -2*h at d1
  change Q.coeff 1 = (-2*h)*u at d2
  change Q.coeff 2 = (-2*h)*(u^2/2+h^2/6) at d3
  have rewrite_pair : C (4 : F) * (exp8 z L).det * D = X^11*(C 4*(C₀*Q)) := by
    rw [hC,hQ']
    ring
  change (C (4 : F) * (exp8 z L).det * D).coeff 11 = _ ∧
    (C (4 : F) * (exp8 z L).det * D).coeff 12 = _ ∧
    (C (4 : F) * (exp8 z L).det * D).coeff 13 = _
  rw [rewrite_pair, coeff_shift _ 11 11 (by decide), coeff_shift _ 11 12 (by decide),
    coeff_shift _ 11 13 (by decide)]
  simp only [coeff_C_mul, Nat.reduceSub]
  obtain ⟨p0,p1,p2⟩ := low_product C₀ Q
  rw [p0,p1,p2,c10,c11,c12,d1,d2,d3]
  exact ⟨by ring, by ring, by ring⟩

/-- If two polynomials differ by X^m, their coefficients below m agree. -/
theorem coeff_eq_of_dvd_sub {P Q : F[X]} {m d : ℕ} (h : X^m ∣ P-Q) (hd : d < m) :
    P.coeff d = Q.coeff d := by
  have H := X_pow_dvd_iff.mp h d hd
  rw [coeff_sub] at H
  exact sub_eq_zero.mp H

private theorem long_center_difference (z L : Fin 5 → F) (o m : F)
    (hz : ∑ j, centeredKeys z o j = 0) :
    X^15 ∣ (exp8 z L).det -
      expPoly8 (o * ∑ j, L j)*(exp8 (centeredKeys z o) (centeredKeys L m)).det := by
  apply X_pow_dvd_iff.mpr
  intro d hd
  rw [coeff_sub]
  exact sub_eq_zero.mpr (centered_det_common_phase z L o m hz hd)

/-- Ordered physical substitution with precision through degree fifteen.
Multiplication by the actual short bracket raises long precision X^15 to X^16. -/
theorem actual_pair_centered_difference16
    (z : Fin 5 → F) (H : Fin 3 → F) (i j ell s o m oC δ y : F)
    (hz : ∑ k, centeredKeys z o k = 0) (hN : i+j = s-ell) :
    let L := pairedLongLabels H i j
    let g := 200 + o*(∑ k, H k) - δ*s + δ*oC
    let u := g+δ*(ell-oC)
    let h := y*(i-j)
    X^16 ∣ expPairMainAfter z H (o+δ+y) (o+δ-y) i j -
        C (4 : F) * (exp8 (centeredKeys z o) (centeredKeys L m)).det *
        (expPoly8 (u-h)-expPoly8 (u+h)) := by
  dsimp
  let L := pairedLongLabels H i j
  let a := o * ∑ k, L k
  let y₁ := o+δ+y
  let y₂ := o+δ-y
  let u := 200 + o*(∑ k, H k) - δ*s + δ*oC+δ*(ell-oC)
  let h := y*(i-j)
  let C₀ := (exp8 (centeredKeys z o) (centeredKeys L m)).det
  let Q := physicalShortAfter y₁ y₂ i j
  let D := expPoly8 (u-h)-expPoly8 (u+h)
  have longSum : (∑ k, L k) = (∑ k, H k)+i+j := by
    simp [L, pairedLongLabels, Fin.sum_univ_five, Fin.sum_univ_three]
  have ⟨e1,e2⟩ := translated_short_exponents o (∑ k, H k) s i j ell δ y hN
  have r1 : a + (200-y₁*i-y₂*j) = u-h := by
    dsimp only [a,y₁,y₂,u,h]
    rw [longSum]
    calc
      _ = 200 + o*(∑ k, H k) - δ*s + δ*ell-y*(i-j) := e1
      _ = _ := by ring
  have r2 : a + (200-y₁*j-y₂*i) = u+h := by
    dsimp only [a,y₁,y₂,u,h]
    rw [longSum]
    calc
      _ = 200 + o*(∑ k, H k) - δ*s + δ*ell+y*(i-j) := e2
      _ = _ := by ring
  let B := expPoly8 (200-y₁*i-y₂*j) - expPoly8 (200-y₁*j-y₂*i)
  have qB : X^6 ∣ Q-B := by
    apply X_pow_dvd_iff.mpr
    intro d hd
    rw [coeff_sub]
    exact sub_eq_zero.mpr (physicalShort_low y₁ y₂ i j (by omega))
  obtain ⟨E,hE⟩ := qB
  obtain ⟨T₁,hT₁⟩ := expPoly8_add_congruence a (200-y₁*i-y₂*j)
  obtain ⟨T₂,hT₂⟩ := expPoly8_add_congruence a (200-y₁*j-y₂*i)
  rw [r1] at hT₁
  rw [r2] at hT₂
  have short : expPoly8 a*Q-D = X^6*(expPoly8 a*E+X^3*(T₁-T₂)) := by
    calc
      _ = expPoly8 a*(Q-B) +
          (expPoly8 a*expPoly8 (200-y₁*i-y₂*j)-expPoly8 (u-h)) -
          (expPoly8 a*expPoly8 (200-y₁*j-y₂*i)-expPoly8 (u+h)) := by dsimp [B,D]; ring
      _ = _ := by rw [hE,hT₁,hT₂]; ring
  obtain ⟨J,hJ⟩ := long_center_difference z L o m hz
  obtain ⟨K,hK⟩ := exp8_det_order (centeredKeys z o) (centeredKeys L m)
  change C₀ = X^10*K at hK
  change (exp8 z L).det - expPoly8 a*C₀ = X^15*J at hJ
  have hQ : X ∣ Q := physicalShort_dvd y₁ y₂ i j
  obtain ⟨U,hU⟩ := hQ
  change X^16 ∣ C (4 : F)*(exp8 z L).det*Q-C 4*C₀*D
  refine ⟨C 4 * (J*U + K*(expPoly8 a*E+X^3*(T₁-T₂))), ?_⟩
  calc
    _ = C 4 * (((exp8 z L).det - expPoly8 a*C₀)*Q + C₀*(expPoly8 a*Q-D)) := by ring
    _ = _ := by rw [hJ,short,hK,hU]; ring

/-- Degree-fourteen receiver for the original pair. -/
theorem actual_pair_centered_difference15
    (z : Fin 5 → F) (H : Fin 3 → F) (i j ell s o m oC δ y : F)
    (hz : ∑ k, centeredKeys z o k = 0) (hN : i+j = s-ell) :
    let L := pairedLongLabels H i j
    let g := 200 + o*(∑ k, H k) - δ*s + δ*oC
    let u := g+δ*(ell-oC)
    let h := y*(i-j)
    X^15 ∣ expPairMainAfter z H (o+δ+y) (o+δ-y) i j -
        C (4 : F) * (exp8 (centeredKeys z o) (centeredKeys L m)).det *
        (expPoly8 (u-h)-expPoly8 (u+h)) := by
  exact dvd_trans (pow_dvd_pow X (by decide : 15 ≤ 16))
    (actual_pair_centered_difference16 z H i j ell s o m oC δ y hz hN)

/-- Degree-thirteen receiver for the original pair. -/
theorem actual_pair_centered_difference
    (z : Fin 5 → F) (H : Fin 3 → F) (i j ell s o m oC δ y : F)
    (hz : ∑ k, centeredKeys z o k = 0) (hN : i+j = s-ell) :
    let L := pairedLongLabels H i j
    let g := 200 + o*(∑ k, H k) - δ*s + δ*oC
    let u := g+δ*(ell-oC)
    let h := y*(i-j)
    X^14 ∣ expPairMainAfter z H (o+δ+y) (o+δ-y) i j -
        C (4 : F) * (exp8 (centeredKeys z o) (centeredKeys L m)).det *
        (expPoly8 (u-h)-expPoly8 (u+h)) := by
  exact dvd_trans (pow_dvd_pow X (by decide : 14 ≤ 15))
    (actual_pair_centered_difference15 z H i j ell s o m oC δ y hz hN)

/-- Exact original ordered pair coefficient 11, 12 and 13, before combining
the three terms and proving that the leading Vandermonde weights match the
constant-column residue weights. -/
theorem actual_original_pair_grades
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
    let P := expPairMainAfter z H (o+δ+y) (o+δ-y) i j
    P.coeff 11 = w ∧ P.coeff 12 = w*u ∧
      P.coeff 13 = w*(centeredE2 Z*centeredE2 L+u^2/2+h^2/6) := by
  have hd := actual_pair_centered_difference z H i j ell s o m oC δ y hz hN
  have h := centered_pair_grades (centeredKeys z o) (centeredKeys (pairedLongLabels H i j) m)
    hz hL (200 + o*(∑ k, H k) - δ*s + δ*oC+δ*(ell-oC)) (y*(i-j))
  exact ⟨(coeff_eq_of_dvd_sub hd (by decide : 11 < 14)).trans h.1,
    (coeff_eq_of_dvd_sub hd (by decide : 12 < 14)).trans h.2.1,
    (coeff_eq_of_dvd_sub hd (by decide : 13 < 14)).trans h.2.2⟩

end RF.CyclicRootRoles.At22.ZeroRepeat
