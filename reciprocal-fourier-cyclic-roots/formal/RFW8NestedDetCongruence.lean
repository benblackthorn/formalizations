module

public import RFW8NestedTruncatedLog
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Fin

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace RF.Central11.W8Nested

open Polynomial
open scoped BigOperators

/-- Determinants preserve entrywise congruence modulo a principal ideal.
This exact algebra lemma is independent of the label volume. -/
theorem det_sub_dvd_of_entries {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (a : R) (M N : Matrix ι ι R) (h : ∀ i j, a ∣ M i j-N i j) :
    a ∣ M.det-N.det := by
  let I : Ideal R := Ideal.span {a}
  let f := Ideal.Quotient.mk I
  have eq : f.mapMatrix M = f.mapMatrix N := by
    apply Matrix.ext
    intro i j
    change f (M i j) = f (N i j)
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (h i j))
  have hm : M.det-N.det ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (M.det-N.det)=0
    rw [map_sub,RingHom.map_det,RingHom.map_det,eq,sub_self]
  exact Ideal.mem_span_singleton.mp hm

/-- Matrix of shifted powers with integer products of residue representatives. -/
@[expose] def rawModMatrix (p c : Fin 5 → K) :
    Matrix (Fin 5) (Fin 5) K[X] :=
  fun i j => (1+X)^((p i).val*(c j).val)

/-- Matrix of truncated logarithmic exponential approximations. -/
@[expose] def approxMatrix (p c : Fin 5 → K) :
    Matrix (Fin 5) (Fin 5) K[X] :=
  fun i j => expApprox (p i*c j)

theorem raw_approx_entry (p c : Fin 5 → K) (i j : Fin 5) :
    (X : K[X])^11 ∣ rawModMatrix p c i j-approxMatrix p c i j := by
  simpa [rawModMatrix,approxMatrix,Nat.cast_mul,ZMod.natCast_zmod_val] using
    binomial_log_mod11 ((p i).val*(c j).val)

/-- Formal exponential matrix equals the polynomial composition with
the exact truncated logarithm. -/
theorem approx_matrix_eq_comp (p c : Fin 5 → K) :
    approxMatrix p c =
      (expPolynomial p c).map (Polynomial.compRingHom truncatedLog) := by
  apply Matrix.ext
  intro i j
  unfold approxMatrix
  change expApprox (p i*c j) =
    (Polynomial.compRingHom truncatedLog) (expPolynomial p c i j)
  simp only [expPolynomial,expApprox,map_sum,map_mul,map_pow,
    Polynomial.coe_compRingHom_apply,C_comp,X_comp]

/-- Comp of the explicit graded factorization. -/
theorem approx_matrix_factor (u v : FiveCode) (p c : Fin 5 → K)
    (hp : ∀ i, (p i)^5=u.e1*(p i)^4-u.e2*(p i)^3+
      u.e3*(p i)^2-u.e4*p i+u.e5)
    (hc : ∀ j, (c j)^5=v.e1*(c j)^4-v.e2*(c j)^3+
      v.e3*(c j)^2-v.e4*c j+v.e5) :
    approxMatrix p c = vanderC p *
      (rowShifted u v).map (Polynomial.compRingHom truncatedLog) *
        (vanderC c).transpose := by
  rw [approx_matrix_eq_comp,exp_polynomial_factor u v p c hp hc,
    Matrix.map_mul,Matrix.map_mul]
  have row : (vanderC p).map (Polynomial.compRingHom truncatedLog) = vanderC p := by
    ext i j
    simp [vanderC]
  have col : ((vanderC c).transpose).map (Polynomial.compRingHom truncatedLog) =
      (vanderC c).transpose := by
    ext i j
    simp [vanderC]
  rw [row,col]

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Left and right inverse of the actual constant Vandermonde. -/
private theorem vander_inverse_left (p : Fin 5 → K) (hp : Function.Injective p) :
    ((Matrix.vandermonde p)⁻¹).map C * vanderC p =
      (1 : Matrix (Fin 5) (Fin 5) K[X]) := by
  have e := Matrix.nonsing_inv_mul (Matrix.vandermonde p)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hp))
  rw [vanderC,← Matrix.map_mul,e]
  ext i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

private theorem vander_inverse_right (p : Fin 5 → K) (hp : Function.Injective p) :
    vanderC p * ((Matrix.vandermonde p)⁻¹).map C =
      (1 : Matrix (Fin 5) (Fin 5) K[X]) := by
  have e := Matrix.mul_nonsing_inv (Matrix.vandermonde p)
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hp))
  rw [vanderC,← Matrix.map_mul,e]
  ext i j
  by_cases h : i=j <;> simp [Matrix.one_apply,h]

private theorem row_shifted_comp_grade (u v : FiveCode) (i j : Fin 5) :
    (X : K[X])^i.val ∣
      ((rowShifted u v).map (Polynomial.compRingHom truncatedLog)) i j := by
  change (X : K[X])^i.val ∣
    (Polynomial.compRingHom truncatedLog) (X^i.val *
      normalPolynomial (remAt u) (remAt v) i j)
  rw [map_mul,map_pow,Polynomial.coe_compRingHom_apply,X_comp]
  obtain ⟨Q,hQ⟩ := truncated_log_grade
  rw [hQ,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

/-- The ten row grades survive the entrywise logarithm replacement.
After factoring each grade, the error has order at least 7, since
the greatest row grade is 4 and the original entry error is order 11.
The determinant error therefore has order 17. -/
theorem raw_minor_mod17 (u v : FiveCode) (p c : Fin 5 → K)
    (inj : Function.Injective p)
    (hp : ∀ i, (p i)^5=u.e1*(p i)^4-u.e2*(p i)^3+
      u.e3*(p i)^2-u.e4*p i+u.e5)
    (hc : ∀ j, (c j)^5=v.e1*(c j)^4-v.e2*(c j)^3+
      v.e3*(c j)^2-v.e4*c j+v.e5) :
    (X : K[X])^17 ∣ (rawModMatrix p c).det-(approxMatrix p c).det := by
  let I := ((Matrix.vandermonde p)⁻¹).map C
  let V := vanderC p
  let A := I*rawModMatrix p c
  let B := I*approxMatrix p c
  have il : I*V=1 := vander_inverse_left p inj
  have ir : V*I=1 := vander_inverse_right p inj
  have bGrade (i j : Fin 5) : (X : K[X])^i.val ∣ B i j := by
    change (X : K[X])^i.val ∣ (I*approxMatrix p c) i j
    rw [approx_matrix_factor u v p c hp hc,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,il,one_mul,Matrix.mul_apply]
    apply Finset.dvd_sum
    intro k _
    exact dvd_mul_of_dvd_left (row_shifted_comp_grade u v i k) _
  have error (i j : Fin 5) : (X : K[X])^11 ∣ A i j-B i j := by
    change (X : K[X])^11 ∣ (I*rawModMatrix p c) i j-(I*approxMatrix p c) i j
    rw [Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (raw_approx_entry p c k j) _
  have aGrade (i j : Fin 5) : (X : K[X])^i.val ∣ A i j := by
    have h11 : (X : K[X])^i.val ∣ (X : K[X])^11 :=
      pow_dvd_pow _ (by have := i.isLt; omega)
    have e := dvd_add (h11.trans (error i j)) (bGrade i j)
    rw [sub_add_cancel] at e
    exact e
  choose a ha using aGrade
  choose b hb using bGrade
  let Da : Matrix (Fin 5) (Fin 5) K[X] := a
  let Db : Matrix (Fin 5) (Fin 5) K[X] := b
  let G := Matrix.diagonal (fun i : Fin 5 => (X : K[X])^i.val)
  have ae : A=G*Da := by
    apply Matrix.ext
    intro i j
    rw [show (G*Da) i j=X^i.val*a i j by rw [Matrix.diagonal_mul]]
    exact ha i j
  have be : B=G*Db := by
    apply Matrix.ext
    intro i j
    rw [show (G*Db) i j=X^i.val*b i j by rw [Matrix.diagonal_mul]]
    exact hb i j
  have quotError (i j : Fin 5) : (X : K[X])^7 ∣ Da i j-Db i j := by
    apply X_pow_dvd_iff.mpr
    intro r hr
    have e := X_pow_dvd_iff.mp (error i j) (r+i.val)
      (by have := i.isLt; omega)
    rw [ha i j,hb i j,← mul_sub,coeff_X_pow_mul] at e
    exact e
  obtain ⟨Q,hQ⟩ := det_sub_dvd_of_entries (X^7 : K[X]) Da Db quotError
  have raw : rawModMatrix p c = V*(G*Da) := by
    rw [← ae,show A=I*rawModMatrix p c from rfl,← Matrix.mul_assoc,ir,one_mul]
  have approx : approxMatrix p c = V*(G*Db) := by
    rw [← be,show B=I*approxMatrix p c from rfl,← Matrix.mul_assoc,ir,one_mul]
  have grade : G.det=(X : K[X])^10 := by
    unfold G
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_succ,pow_add]; ring
  rw [raw,approx,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,grade]
  have split : V.det*((X : K[X])^10*Da.det)-
      V.det*(X^10*Db.det) = V.det*X^10*(Da.det-Db.det) := by ring
  rw [split,hQ]
  refine ⟨V.det*Q,?_⟩
  ring

end RF.Central11.W8Nested
end
