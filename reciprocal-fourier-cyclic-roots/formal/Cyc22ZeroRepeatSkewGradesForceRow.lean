module

public import Cyc22ZeroRepeatSkewScalarCertificates
import Mathlib.Algebra.BigOperators.Fin

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

/-- Literal grade implications once the original column normalization is
identified. The scalar m is only a column-label scale: it is never applied
to the original Fourier rank condition or to the row normalization. -/
theorem skew_grades_force_row_shape {Z : Finset K} (r : OmittedFive Z)
    (hZ : Z.card = 5) (t : Fin 3) (m y u v s p q2 : K) (hm : m ≠ 0) (hy : y ≠ 0)
    (hu : u = m^4*skewSlope t) (hv : v = m^5*skewIntercept t)
    (hs : s = m*skewS t) (hp : p = m^2*skewP t) (hq : q2 = m^2*skewQ2 t)
    (gradeTwo : (r.e2+y^2)*(s*u+v) = (2/3)*s*y^2*u)
    (gradeThree : r.p3*(5*q2*u-3*((s^2-p)*u+s*v)) = 0) :
    Z = standardSkewRow.image (fun x => omittedCenter Z+(y/skewHalfGap t)*x) := by
  obtain ⟨_,_,_,_,den,nc,g⟩ := skew_chart_scalar_records t
  have cubicNZ : 5*q2*u-3*((s^2-p)*u+s*v) ≠ 0 := by
    have scaled : 5*q2*u-3*((s^2-p)*u+s*v) =
        m^6*(5*skewQ2 t*skewSlope t-
          3*(((skewS t)^2-skewP t)*skewSlope t+skewS t*skewIntercept t)) := by
      rw [hu,hv,hs,hp,hq]
      ring
    rw [scaled]
    exact mul_ne_zero (pow_ne_zero _ hm) nc
  have p3 : r.p3 = 0 := (mul_eq_zero.mp gradeThree).resolve_right cubicNZ
  have p2e : r.p2+2*r.e2 = 0 := by
    calc
      _ = (∑ i,r.t i)^2 := by
        simp only [OmittedFive.p2,OmittedFive.e2,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
          show (0 : Fin 4).succ = 1 by rfl, show (0 : Fin 3).succ.succ = 2 by rfl,
          show (0 : Fin 2).succ.succ.succ = 3 by rfl,
          show (0 : Fin 1).succ.succ.succ.succ = 4 by rfl]
        ring
      _ = 0 := by rw [r.sum_zero hZ]; simp
  let d := skewS t*skewSlope t+skewIntercept t
  have scaledTwo : m^5*((r.e2+y^2)*d-(2/3)*skewS t*y^2*skewSlope t) = 0 := by
    rw [hu,hv,hs] at gradeTwo
    linear_combination gradeTwo
  have bare := (mul_eq_zero.mp scaledTwo).resolve_left (pow_ne_zero _ hm)
  have p2 : r.p2 = skewEta t*y^2 := by
    have e : (3*(r.p2-skewEta t*y^2))*d=0 := by
      have b3 : 3*(r.e2+y^2)*d-2*skewS t*y^2*skewSlope t=0 := by
        have b := congrArg (fun k : K => 3*k) bare
        simp only [mul_zero] at b
        have f : (3 : K)*(2/3) = 2 := mul_div_cancel₀ _ (by decide)
        linear_combination b+y^2*skewS t*skewSlope t*f
      dsimp [d] at b3 ⊢
      linear_combination -2*b3+3*d*p2e-y^2*g
    have h := (mul_eq_zero.mp e).resolve_right den
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by decide : (3 : K) ≠ 0))
  let o := omittedCenter Z
  let f : K → K := fun x => (x-o)/y
  let S := Z.image f
  have fi : Function.Injective f := by
    intro a b eq
    have h : a-o = b-o := by
      have e := congrArg (fun v : K => v*y) eq
      simpa only [f,div_mul_cancel₀ _ hy] using e
    simpa using congrArg (fun k : K => k+o) h
  have sum (j : ℕ) : (∑ x ∈ S,x^j)*y^j = ∑ i,(r.t i)^j := by
    unfold S
    rw [Finset.sum_image fi.injOn,Finset.sum_mul]
    have e : (∑ i,(r.t i)^j) = ∑ x ∈ Z,(x-o)^j :=
      (r.listing.sum_comp (fun v => (v.val-o)^j)).trans
        (Finset.sum_coe_sort Z (fun x => (x-o)^j))
    rw [e]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [f]
    rw [← mul_pow,div_mul_cancel₀ _ hy]
  have center : (∑ x ∈ S,x) = 0 := by
    have h := sum 1
    simp only [pow_one,r.sum_zero hZ] at h
    exact (mul_eq_zero.mp h).resolve_right hy
  have mem : S ∈ centeredFiveSets := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,center⟩
    unfold S
    rw [Finset.card_image_of_injective _ fi,hZ]
  have m2 : (∑ x ∈ S,x^2) = skewEta t := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hy)
    exact (sum 2).trans p2
  have m3 : (∑ x ∈ S,x^3) = 0 :=
    (mul_eq_zero.mp ((sum 3).trans p3)).resolve_right (pow_ne_zero 3 hy)
  have row := centered_row_skew_cut t ⟨S,mem⟩ m2 m3
  let back : K → K := fun x => o+y*x
  have undo : ∀ x : K, back (f x) = x := by
    intro x
    dsimp [back,f]
    field_simp [hy]; ring
  have unmap : S.image back = Z := by
    unfold S
    rw [Finset.image_image]
    rw [show back ∘ f = id from funext undo,Finset.image_id]
  change S = _ at row
  rw [row] at unmap
  calc
    Z = (standardSkewRow.image (fun x => x/skewHalfGap t)).image back := unmap.symm
    _ = _ := by
      rw [Finset.image_image]
      apply congrArg (fun k : K → K => standardSkewRow.image k)
      funext k
      dsimp [back]
      rw [div_eq_mul_inv,div_eq_mul_inv]
      ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
