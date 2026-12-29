module

import Mathlib.Algebra.Order.Ring.Star
import Cyc22ZeroRepeatPhysicalPairCubic
public import Cyc22BandEightOneRepeatMeanScalar
public import Cyc22ZeroRepeatCenteredLeadingWeightReadback
public import Cyc22ZeroRepeatActualLowCoefficients
public import Cyc22ZeroRepeatExpCentering

import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

open RF.CyclicRootRoles.At22.ZeroRepeat renaming low_product_three → coeff_prod_three

open RF.CyclicRootRoles.At22.ZeroRepeat renaming low_product → coeff_prod_first_three

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight

open Matrix Polynomial
open scoped BigOperators Classical
open BandEight.ConstantRows (vandermonde_translation_det)
open RF.CyclicRootRoles.At22.ZeroRepeat
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem leading_read (z L : Fin 5 → K) :
    centeredLeading z L = (288 : K)⁻¹*(Matrix.vandermonde z).det*(Matrix.vandermonde L).det := by
  have V (x : Fin 5 → K) : vand5 x = Matrix.vandermonde x := by ext i j; rfl
  have fac : (∏ j : Fin 5, (j.val.factorial : K)) = 288 := by decide
  rw [centeredLeading,V,V,Finset.prod_inv_distrib,fac]
  ring

private theorem exp_first_two (a : K) :
    (expPoly8 a).coeff 0=1 ∧ (expPoly8 a).coeff 1=a ∧
      (expPoly8 a).coeff 2=a^2/2 := by
  have h2 : (2 : K)⁻¹ = 6 := inv_eq_of_mul_eq_one_right (by decide)
  simp [expPoly8_coeff,h2,div_eq_mul_inv]

private theorem exp_product_low {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → K) :
    (∏ i ∈ S, expPoly8 (f i)).coeff 0 = 1 ∧
      (∏ i ∈ S, expPoly8 (f i)).coeff 1 = ∑ i ∈ S,f i := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty,coeff_one]; simp
  | @insert i T hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      have h := coeff_prod_first_three (expPoly8 (f i)) (∏ k ∈ T, expPoly8 (f k))
      rw [h.1,h.2.1,(exp_first_two (f i)).1,(exp_first_two (f i)).2.1,ih.1,ih.2]
      simp [add_comm]

/-- Average of five indexed entries. -/
@[expose] def mean5 (z : Fin 5 → K) : K := (∑ i,z i)/5

private theorem mean5_center (z : Fin 5 → K) : (∑ i,centeredKeys z (mean5 z) i)=0 := by
  simp only [centeredKeys,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mean5]
  field_simp [(by decide : (5:K) ≠ 0)]; ring

/-- Only the two first actual long coefficients, with no assumption that
the ordered physical Z or H+v keys were previously centered. -/
theorem oneRepeat_long10_11 (z L : Fin 5 → K) :
    let J := (288 : K)⁻¹*(Matrix.vandermonde z).det*(Matrix.vandermonde L).det
    (exp8 z L).det.coeff 10 = J ∧
      (exp8 z L).det.coeff 11 = J*((∑ i,z i)*(∑ j,L j)/5) := by
  let o := mean5 z
  let m := mean5 L
  let z0 := centeredKeys z o
  let L0 := centeredKeys L m
  let P := ∏ i : Fin 5, expPoly8 (m*z0 i)
  let Q := ∏ j : Fin 5, expPoly8 (o*L j)
  let J := (288 : K)⁻¹*(Matrix.vandermonde z).det*(Matrix.vandermonde L).det
  have readJ : centeredLeading z0 L0 = J := by
    rw [leading_read]
    change (288 : K)⁻¹*(Matrix.vandermonde (fun i => z i-o)).det*
      (Matrix.vandermonde (fun j => L j-m)).det = _
    rw [vandermonde_translation_det,vandermonde_translation_det]
  obtain ⟨B,hB⟩ := exp8_det_order z0 L0
  obtain ⟨b10,b11,_⟩ := centered_actual_coeff_10_11_12 z0 L0 (mean5_center z) (mean5_center L)
  have b0 : B.coeff 0=J := by
    simpa only [hB,coeff_X_pow_mul',show (10 : ℕ) ≤ 10 by decide,ite_true,
      Nat.sub_self,readJ] using b10
  have b1 : B.coeff 1=0 := by
    simpa only [hB,coeff_X_pow_mul',show (10 : ℕ) ≤ 11 by decide,ite_true,
      show (11:ℕ)-10=1 by decide] using b11
  have pl := exp_product_low Finset.univ (fun i : Fin 5 => m*z0 i)
  have qr := exp_product_low Finset.univ (fun j : Fin 5 => o*L j)
  have p1 : P.coeff 1=0 := by
    rw [show P.coeff 1 = ∑ i : Fin 5,m*z0 i from pl.2,← Finset.mul_sum,mean5_center z,mul_zero]
  have q1 : Q.coeff 1=(∑ i,z i)*(∑ j,L j)/5 := by
    rw [show Q.coeff 1 = ∑ j : Fin 5,o*L j from qr.2, ← Finset.mul_sum]
    dsimp [o,mean5]
    rw [div_eq_mul_inv,div_eq_mul_inv]
    ring
  have factor : P*(exp8 z0 L0).det*Q = X^10*((P*B)*Q) := by rw [hB]; ring
  have bridge (d : ℕ) (hd : d<15) :
      (exp8 z L).det.coeff d = (X^10*((P*B)*Q)).coeff d := by
    rw [← factor]
    exact centered_det_with_factors z L o m hd
  have p0 : P.coeff 0 = 1 := pl.1
  have pb := coeff_prod_first_three P B
  have pbq := coeff_prod_first_three (P*B) Q
  simp only [p0,p1,b0,b1,one_mul,zero_mul,mul_zero,add_zero] at pb
  refine ⟨?_,?_⟩
  · rw [bridge 10 (by decide),coeff_X_pow_mul',ite_eq_left (by decide : (10:ℕ) ≤ 10),
      Nat.sub_self,pbq.1,pb.1,qr.1,mul_one]
  · rw [bridge 11 (by decide),coeff_X_pow_mul',ite_eq_left (by decide : (10:ℕ) ≤ 11),
      show (11:ℕ)-10=1 by decide,pbq.2.1,pb.1,pb.2.1,qr.1,q1,zero_mul,add_zero]

/-- The actual H columns followed by one exclusive minority key. The
repeated key h goes only into the short factor below, never into H. -/
@[expose] def oneRepeatLongKeys (H : Fin 4 → K) (v : K) : Fin 5 → K := Fin.lastCases v H

private theorem oneRepeatLongKeys_injective (H : Fin 4 → K) (v : K)
    (hi : Function.Injective H) (hv : ∀ i, H i ≠ v) :
    Function.Injective (oneRepeatLongKeys H v) := by
  intro a b
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · intro _; rfl
    · intro e
      have hit : v = H j := by
        simpa only [oneRepeatLongKeys,Fin.lastCases_last,Fin.lastCases_castSucc] using e
      exact (hv j hit.symm).elim
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · intro e
      have hit : H i = v := by
        simpa only [oneRepeatLongKeys,Fin.lastCases_last,Fin.lastCases_castSucc] using e
      exact (hv i hit).elim
    · intro e
      apply congrArg Fin.castSucc
      apply hi
      simpa only [oneRepeatLongKeys,Fin.lastCases_castSucc] using e

/-- Exact short factor in the integral owner's W=ζ⁻¹ variable, after the
single W^200 column clearing. The ordering is r·h+l·v first, as in
IntegralBordered.borderShort h l r v. -/
@[expose] noncomputable def oneRepeatShortW (l r h v : K) : K[X] :=
  expPoly8 (200-r*h-l*v)-expPoly8 (200-l*h-r*v)

theorem oneRepeat_short_W_0_1_2 (l r h v : K) :
    let P := oneRepeatShortW l r h v
    let D := (r-l)*(v-h)
    P.coeff 0 = 0 ∧ P.coeff 1 = D ∧
      P.coeff 2 = D*(200-(l+r)*(h+v)/2) := by
  let a := 200-r*h-l*v
  let b := 200-l*h-r*v
  obtain ⟨a0,a1,a2⟩ := exp_first_two a
  obtain ⟨b0,b1,b2⟩ := exp_first_two b
  change ((expPoly8 a-expPoly8 b).coeff 0=0 ∧ (expPoly8 a-expPoly8 b).coeff 1=(r-l)*(v-h) ∧
    (expPoly8 a-expPoly8 b).coeff 2=(r-l)*(v-h)*(200-(l+r)*(h+v)/2))
  simp only [coeff_sub,a0,b0,a1,b1,a2,b2,sub_self,true_and]
  constructor <;> dsimp [a,b] <;> field_simp [(by decide : (2:K) ≠ 0)] <;> ring

/-- Twice the long determinant times the short alternating exponential factor. -/
@[expose] noncomputable def oneRepeatExpMainTermW
    (Z : Fin 5 → K) (H : Fin 4 → K) (l r h v : K) : K[X] :=
  C 2*(exp8 Z (oneRepeatLongKeys H v)).det*oneRepeatShortW l r h v

/-- Leading is negative of the ζ-leading with y₁=r,y₂=l; the ratio is
200−M_v, not M_v. Both distinctions come from the real exponents. -/
theorem oneRepeat_exp_main_W_grade11_12
    (Z : Fin 5 → K) (H : Fin 4 → K) (l r h v : K)
    (hZ : Function.Injective Z) (hH : Function.Injective H) (hv : ∀ i, H i ≠ v)
    (hY : l ≠ r) (hvH : v ≠ h) :
    let L := oneRepeatLongKeys H v
    let J := (288 : K)⁻¹*(Matrix.vandermonde Z).det*(Matrix.vandermonde L).det
    let Lead := 2*J*((r-l)*(v-h))
    let P := oneRepeatExpMainTermW Z H l r h v
    Lead ≠ 0 ∧ P.coeff 11 = Lead ∧
      P.coeff 12 = Lead*(200-oneRepeatMixedCoefficient (∑ i,Z i) (l+r) (∑ i,H i) h v) := by
  let L := oneRepeatLongKeys H v
  let D := oneRepeatShortW l r h v
  let J := (288 : K)⁻¹*(Matrix.vandermonde Z).det*(Matrix.vandermonde L).det
  let s := (r-l)*(v-h)
  have hL := oneRepeatLongKeys_injective H v hH hv
  have Jnz : J ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (by decide))
    (Matrix.det_vandermonde_ne_zero_iff.mpr hZ)) (Matrix.det_vandermonde_ne_zero_iff.mpr hL)
  have snz : s ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hY.symm) (sub_ne_zero.mpr hvH)
  have lsum : (∑ j,L j) = (∑ i,H i)+v := by
    rw [Fin.sum_univ_castSucc]
    simp only [L,oneRepeatLongKeys,Fin.lastCases_last,Fin.lastCases_castSucc]
  obtain ⟨B,hB⟩ := exp8_det_order Z L
  obtain ⟨l10,l11⟩ := oneRepeat_long10_11 Z L
  obtain ⟨d0,d1,d2⟩ := oneRepeat_short_W_0_1_2 l r h v
  have b0 : B.coeff 0=J := by
    simpa only [hB,coeff_X_pow_mul',show (10:ℕ) ≤ 10 by decide,ite_true,Nat.sub_self] using l10
  have b1 : B.coeff 1=J*((∑ i,Z i)*((∑ i,H i)+v)/5) := by
    simpa only [hB,coeff_X_pow_mul',show (10:ℕ) ≤ 11 by decide,ite_true,
      show (11:ℕ)-10=1 by decide,lsum] using l11
  have factored : oneRepeatExpMainTermW Z H l r h v = X^10*(C 2*(B*D)) := by
    unfold oneRepeatExpMainTermW
    change C 2*(exp8 Z L).det*D = _
    rw [hB]
    ring
  have low := coeff_prod_first_three B D
  refine ⟨mul_ne_zero (mul_ne_zero (by decide) Jnz) snz,?_,?_⟩
  · rw [factored,coeff_X_pow_mul',ite_eq_left (by decide : (10:ℕ) ≤ 11),
      show (11:ℕ)-10=1 by decide,coeff_C_mul,low.2.1,b0,d0,d1,mul_zero,add_zero]
    ring
  · rw [factored,coeff_X_pow_mul',ite_eq_left (by decide : (10:ℕ) ≤ 12),
      show (12:ℕ)-10=2 by decide,coeff_C_mul,low.2.2,b0,b1,d0,d1,d2,mul_zero,add_zero]
    unfold oneRepeatMixedCoefficient
    field_simp; ring

/-- Use only true grades 11/12 of the two actual cleared-W main terms.
The common multiplication by W^200 cancels only by the grade-11 sum. -/
theorem oneRepeat_mean_of_W_main_low_zeros
    (Z : Fin 5 → K) (H : Fin 4 → K) (l r h v₀ v₁ sumX : K)
    (hZ : Function.Injective Z) (hH : Function.Injective H)
    (hv₀ : ∀ i, H i ≠ v₀) (hv₁ : ∀ i, H i ≠ v₁)
    (hy : l ≠ r) (h₀ : v₀ ≠ h) (h₁ : v₁ ≠ h) (hv : v₀ ≠ v₁)
    (sumComplement : (∑ i,Z i) = -sumX)
    (zeros :
      let P := oneRepeatExpMainTermW Z H l r h v₀+oneRepeatExpMainTermW Z H l r h v₁
      P.coeff 11 = 0 ∧ P.coeff 12 = 0) :
    sumX/6 = (l+r)/2 := by
  have first := oneRepeat_exp_main_W_grade11_12 Z H l r h v₀ hZ hH hv₀ hy h₀
  let L₀ := (oneRepeatExpMainTermW Z H l r h v₀).coeff 11
  let L₁ := (oneRepeatExpMainTermW Z H l r h v₁).coeff 11
  have l0 : L₀ ≠ 0 := by
    change (oneRepeatExpMainTermW Z H l r h v₀).coeff 11 ≠ 0
    rw [first.2.1]
    exact first.1
  obtain ⟨z11,z12⟩ := zeros
  have g11 : L₀+L₁=0 := by simpa only [coeff_add,L₀,L₁] using z11
  have grade (v : K) (hn : ∀ i,H i ≠ v) (nn : v ≠ h) :
      (oneRepeatExpMainTermW Z H l r h v).coeff 12 =
      (oneRepeatExpMainTermW Z H l r h v).coeff 11 *
        (200-oneRepeatMixedCoefficient (∑ i,Z i) (l+r) (∑ i,H i) h v) := by
    have k := oneRepeat_exp_main_W_grade11_12 Z H l r h v hZ hH hn hy nn
    rw [k.2.1]
    exact k.2.2
  rw [coeff_add,grade v₀ hv₀ h₀,grade v₁ hv₁ h₁] at z12
  have g12 : L₀*oneRepeatMixedCoefficient (∑ i,Z i) (l+r) (∑ i,H i) h v₀+
      L₁*oneRepeatMixedCoefficient (∑ i,Z i) (l+r) (∑ i,H i) h v₁ = 0 := by
    change L₀*(200-oneRepeatMixedCoefficient (∑ i,Z i) (l+r) (∑ i,H i) h v₀)+
      L₁*(200-oneRepeatMixedCoefficient (∑ i,Z i) (l+r) (∑ i,H i) h v₁)=0 at z12
    linear_combination 200*g11-z12
  exact oneRepeat_mean_of_absolute_grades sumX (l+r) (∑ i,Z i) (∑ i,H i) h v₀ v₁
    L₀ L₁ hv l0 sumComplement g11 g12

private theorem exp_first_three (a : K) : (expPoly8 a).coeff 3=a^3/6 := by
  simp [expPoly8_coeff, div_eq_mul_inv,Nat.factorial]

private theorem exp_product_quadratic {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → K) :
    (∏ i ∈ S, expPoly8 (f i)).coeff 2 = (∑ i ∈ S,f i)^2/2 := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty,coeff_one]; simp
  | @insert i T hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      have h := coeff_prod_first_three (expPoly8 (f i)) (∏ k ∈ T, expPoly8 (f k))
      obtain ⟨a0,a1,a2⟩ := exp_first_two (f i)
      obtain ⟨b0,b1⟩ := exp_product_low T f
      rw [h.2.2,a0,a1,a2,b0,b1,ih]
      field_simp [(by decide : (2:K) ≠ 0)]; ring

/-- The same original ordered determinant, now including its degree-12
coefficient. The translation factor contributes P²/2, not a new moment. -/
theorem oneRepeat_long12 (z L : Fin 5 → K) :
    let o := mean5 z
    let m := mean5 L
    let J := (288 : K)⁻¹*(Matrix.vandermonde z).det*(Matrix.vandermonde L).det
    let A := (∑ i,z i)*(∑ j,L j)/5
    (exp8 z L).det.coeff 12 =
      J*(A^2/2+centeredE2 (centeredKeys z o)*centeredE2 (centeredKeys L m)) := by
  let o := mean5 z
  let m := mean5 L
  let z0 := centeredKeys z o
  let L0 := centeredKeys L m
  let P := ∏ i : Fin 5, expPoly8 (m*z0 i)
  let Q := ∏ j : Fin 5, expPoly8 (o*L j)
  let J := (288 : K)⁻¹*(Matrix.vandermonde z).det*(Matrix.vandermonde L).det
  let A := (∑ i,z i)*(∑ j,L j)/5
  have readJ : centeredLeading z0 L0 = J := by
    rw [leading_read]
    change (288 : K)⁻¹*(Matrix.vandermonde (fun i => z i-o)).det*
      (Matrix.vandermonde (fun j => L j-m)).det = _
    rw [vandermonde_translation_det,vandermonde_translation_det]
  obtain ⟨B,hB⟩ := exp8_det_order z0 L0
  obtain ⟨b10,b11,b12⟩ := centered_actual_coeff_10_11_12 z0 L0
    (mean5_center z) (mean5_center L)
  have b0 : B.coeff 0=J := by
    simpa only [hB,coeff_X_pow_mul',show (10 : ℕ) ≤ 10 by decide,ite_true,
      Nat.sub_self,readJ] using b10
  have b1 : B.coeff 1=0 := by
    simpa only [hB,coeff_X_pow_mul',show (10 : ℕ) ≤ 11 by decide,ite_true,
      show (11:ℕ)-10=1 by decide] using b11
  have b2 : B.coeff 2=J*centeredE2 z0*centeredE2 L0 := by
    simpa only [hB,coeff_X_pow_mul',show (10 : ℕ) ≤ 12 by decide,ite_true,
      show (12:ℕ)-10=2 by decide,readJ] using b12
  have ps : (∑ i : Fin 5,m*z0 i)=0 := by
    rw [← Finset.mul_sum,mean5_center z,mul_zero]
  have qs : (∑ j : Fin 5,o*L j)=A := by
    rw [← Finset.mul_sum]
    dsimp only [o,mean5,A]
    ring
  obtain ⟨p0,p1⟩ := exp_product_low Finset.univ (fun i : Fin 5 => m*z0 i)
  obtain ⟨q0,q1⟩ := exp_product_low Finset.univ (fun j : Fin 5 => o*L j)
  have p2 := exp_product_quadratic Finset.univ (fun i : Fin 5 => m*z0 i)
  have q2 := exp_product_quadratic Finset.univ (fun j : Fin 5 => o*L j)
  rw [ps] at p1 p2
  rw [qs] at q1 q2
  have factor : P*(exp8 z0 L0).det*Q = X^10*((P*B)*Q) := by rw [hB]; ring
  change ((exp8 z L).det).coeff 12 = J*(A^2/2+centeredE2 z0*centeredE2 L0)
  rw [centered_det_with_factors z L o m (by decide : 12<15)]
  change (P*(exp8 z0 L0).det*Q).coeff 12 = _
  rw [factor,coeff_X_pow_mul',ite_eq_left (by decide : (10:ℕ) ≤ 12),show (12:ℕ)-10=2 by decide]
  obtain ⟨d0,d1,d2⟩ := coeff_prod_first_three P B
  rw [(coeff_prod_first_three (P*B) Q).2.2,d0,d1,d2]
  change (P.coeff 0*B.coeff 0)*Q.coeff 2+
    (P.coeff 0*B.coeff 1+P.coeff 1*B.coeff 0)*Q.coeff 1+
    (P.coeff 0*B.coeff 2+P.coeff 1*B.coeff 1+P.coeff 2*B.coeff 0)*Q.coeff 0 = _
  rw [b0,b1,b2]
  dsimp only [P,Q]
  rw [p0,p1,p2,q0,q1,q2]
  ring

theorem oneRepeat_short_W_3 (l r h v : K) :
    let D := (r-l)*(v-h)
    let B := 200-(l+r)*(h+v)/2
    (oneRepeatShortW l r h v).coeff 3 =
      D*(B^2/2+((r-l)/2)^2*(v-h)^2/6) := by
  dsimp only [oneRepeatShortW]
  rw [coeff_sub,exp_first_three,exp_first_three]
  field_simp [(by decide : (2:K) ≠ 0), (by decide : (6:K) ≠ 0)]; ring

/-- Grade 13 of the literal integral-owner W main term. Valid without
mean equality or parity symmetry; the short shift is the actual 200. -/
theorem oneRepeat_exp_main_W_grade13
    (Z : Fin 5 → K) (H : Fin 4 → K) (l r h v : K) :
    let L := oneRepeatLongKeys H v
    let M := 200-oneRepeatMixedCoefficient (∑ i,Z i) (l+r) (∑ i,H i) h v
    let P := oneRepeatExpMainTermW Z H l r h v
    P.coeff 13 = P.coeff 11*(M^2/2+
      centeredE2 (centeredKeys Z ((∑ i,Z i)/5))*centeredE2 (centeredKeys L ((∑ i,L i)/5))+
      ((r-l)/2)^2*(v-h)^2/6) := by
  let L := oneRepeatLongKeys H v
  let D := oneRepeatShortW l r h v
  let J := (288 : K)⁻¹*(Matrix.vandermonde Z).det*(Matrix.vandermonde L).det
  let A := (∑ i,Z i)*(∑ j,L j)/5
  obtain ⟨B,hB⟩ := exp8_det_order Z L
  have lsum : (∑ j,L j)=(∑ i,H i)+v := by
    rw [Fin.sum_univ_castSucc]
    simp only [L,oneRepeatLongKeys,Fin.lastCases_last,Fin.lastCases_castSucc]
  obtain ⟨l10,l11⟩ := oneRepeat_long10_11 Z L
  have l12 := oneRepeat_long12 Z L
  obtain ⟨d0,d1,d2⟩ := oneRepeat_short_W_0_1_2 l r h v
  have d3 := oneRepeat_short_W_3 l r h v
  have b0 : B.coeff 0=J := by
    simpa only [hB,coeff_X_pow_mul',show (10:ℕ) ≤ 10 by decide,ite_true,Nat.sub_self] using l10
  have b1 : B.coeff 1=J*A := by
    simpa only [hB,coeff_X_pow_mul',show (10:ℕ) ≤ 11 by decide,ite_true,
      show (11:ℕ)-10=1 by decide] using l11
  have b2 : B.coeff 2=J*(A^2/2+
      centeredE2 (centeredKeys Z (mean5 Z))*centeredE2 (centeredKeys L (mean5 L))) := by
    simpa only [hB,coeff_X_pow_mul',show (10:ℕ) ≤ 12 by decide,ite_true,
      show (12:ℕ)-10=2 by decide] using l12
  have factor : oneRepeatExpMainTermW Z H l r h v = X^10*(C 2*(B*D)) := by
    unfold oneRepeatExpMainTermW
    change C 2*(exp8 Z L).det*D = _
    rw [hB]
    ring
  dsimp only
  rw [factor,coeff_X_pow_mul',ite_eq_left (by decide : (10:ℕ) ≤ 13),
    show (13:ℕ)-10=3 by decide,coeff_C_mul,coeff_prod_three,
    coeff_X_pow_mul',ite_eq_left (by decide : (10:ℕ) ≤ 11),
    show (11:ℕ)-10=1 by decide,coeff_C_mul,(coeff_prod_first_three B D).2.1]
  change 2*(B.coeff 0*D.coeff 3+B.coeff 1*D.coeff 2+
    B.coeff 2*D.coeff 1+B.coeff 3*D.coeff 0) = _
  rw [b0,b1,b2]
  dsimp only [D]
  rw [d0,d1,d2,d3]
  dsimp only [A,mean5]
  rw [lsum]
  unfold oneRepeatMixedCoefficient
  field_simp [(by decide : (2:K) ≠ 0), (by decide : (4:K) ≠ 0),
    (by decide : (5:K) ≠ 0), (by decide : (6:K) ≠ 0)]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight
