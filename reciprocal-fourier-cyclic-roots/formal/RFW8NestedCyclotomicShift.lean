module

public import RFW8NestedShiftedSigned
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace RF.Central11.W8Nested

open Polynomial
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
  (w8NestedAnalyticSum)

private theorem aeval_comp_sub_one (P : ℤ[X]) (w : ℂ) :
    aeval w (P.comp (X-1)) = aeval (w-1) P := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [add_comp,map_add,map_add,ihP,ihQ]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [mul_comp,pow_comp,X_comp]

private theorem shifted_cyclotomic_mod :
    ((cyclotomic 11 ℤ).comp (X+1)).map (Int.castRingHom K) = X^10 := by
  rw [Polynomial.map_comp,map_cyclotomic_int,Polynomial.map_add,
    Polynomial.map_X,Polynomial.map_one]
  simpa only [taylor_apply,map_one] using RF.CyclicRootRoles.At22.Phi11Support.taylor_phi11

private theorem primitive_sub_one_ne {w : ℂ} (hw : IsPrimitiveRoot w 11) :
    w-1 ≠ 0 := by
  intro zero
  have one := sub_eq_zero.mp zero
  have d := hw.dvd_of_pow_eq_one 1 (by rw [one,pow_one])
  exact (by decide : ¬ 11∣(1:ℕ)) d

/-- Integral shifted root divisibility, with the primitive minpoly read
on the actual quotient. In characteristic eleven the shifted Φ11 is
exactly X^10, so the total mapped order is 11+10. -/
theorem cyclotomic_shift_order21 {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (P : ℤ[X]) (grade : (X : ℤ[X])^11 ∣ P)
    (zero : aeval (w-1) P=0) :
    (X : K[X])^21 ∣ P.map (Int.castRingHom K) := by
  obtain ⟨Q,hQ⟩ := grade
  rw [hQ,map_mul,map_pow,aeval_X] at zero
  have qzero : aeval (w-1) Q=0 :=
    (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (primitive_sub_one_ne hw))
  have root : aeval w (Q.comp (X-1))=0 := by
    rw [aeval_comp_sub_one,qzero]
  have dvd := minpoly.isIntegrallyClosed_dvd (hw.isIntegral (by decide)) root
  rw [← cyclotomic_eq_minpoly hw (by decide)] at dvd
  obtain ⟨R,hR⟩ := dvd
  have qfactor : Q=(cyclotomic 11 ℤ).comp (X+1)*R.comp (X+1) := by
    calc
      Q = (Q.comp (X-1)).comp (X+1) := by
        rw [comp_assoc,sub_comp,X_comp,one_comp,
          show (X+1-1 : ℤ[X])=X by ring,comp_X]
      _ = _ := by rw [hR,mul_comp]
  rw [hQ,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,qfactor,
    Polynomial.map_mul,shifted_cyclotomic_mod]
  exact ⟨(R.comp (X+1)).map (Int.castRingHom K),by ring⟩

/-- Actual signed polynomial at a primitive inverse character. -/
theorem shifted_signed_mod21 {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (p : Fin 5 → K) (c : Fin 4 → K) (h : K)
    (zero : w8NestedAnalyticSum w h p c=0) :
    (X : K[X])^21 ∣ (shiftedSigned p c h).map (Int.castRingHom K) := by
  apply cyclotomic_shift_order21 hw _ (shifted_signed_grade p c h)
  rw [shifted_signed_eval hw,zero]

end RF.Central11.W8Nested
end
