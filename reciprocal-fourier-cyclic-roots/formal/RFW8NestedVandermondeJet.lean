module

public import RFW8NestedNormalizedJetDet
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.BigOperators.Fin

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace RF.Central11.W8Nested

open Polynomial
open scoped BigOperators

theorem rem_low_read (u : FiveCode) (k i : Fin 5) :
    remAt u k.val i.val = if k=i then 1 else 0 := by
  fin_cases k <;> fin_cases i <;> simp [remAt,remFive,nextRem]

/-- Every actual root of the genuine quintic has the monic remainder
evaluation for every exponent, not just the low standard basis. -/
theorem rem_power_sum (u : FiveCode) (x : K)
    (hx : x^5=u.e1*x^4-u.e2*x^3+u.e3*x^2-u.e4*x+u.e5) (k : ℕ) :
    (∑ i : Fin 5, remAt u k i.val*x^i.val) = x^k := by
  simpa [Fin.sum_univ_succ,remAt,quotientRead,add_assoc] using quotient_read_power u x hx k

/-- Normalized polynomial matrix with each row shifted by its index. -/
@[expose] noncomputable def rowShifted (u v : FiveCode) : Matrix (Fin 5) (Fin 5) K[X] :=
  fun i j => X^i.val * normalPolynomial (remAt u) (remAt v) i j

/-- Exact coefficient before factoring the row's grade. -/
theorem shifted_coeff_read (u v : FiveCode) (i j : Fin 5) (k : ℕ) :
    (rowShifted u v i j).coeff k =
      if k≤10 then invFact k*remAt u k i.val*remAt v k j.val else 0 := by
  unfold rowShifted
  rw [coeff_X_pow_mul']
  by_cases h : k<5
  · let l : Fin 5 := ⟨k,h⟩
    have left := rem_low_read u l i
    have right := rem_low_read v l j
    change remAt u k i.val = (if l=i then 1 else 0) at left
    change remAt v k j.val = (if l=j then 1 else 0) at right
    rw [ite_eq_left (by omega : k≤10),left,right]
    by_cases e : l=i
    · have ek : k=i.val := congrArg Fin.val e
      rw [ite_eq_left (by omega : i.val≤k),normal_polynomial_coeff,show k-i.val=0 by omega]
      simp [normalJet,e,ek]
    · have ne : k≠i.val := fun eq => e (Fin.ext eq)
      by_cases le : i.val≤k
      · have lt : 0<k-i.val := by omega
        have below : ¬ (5≤k-i.val+i.val ∧ k-i.val+i.val≤10) := by omega
        rw [ite_eq_left le,normal_polynomial_coeff]
        simp [normalJet,show k-i.val≠0 by omega,below,e]
      · simp [le,e]
  · have le : i.val≤k := by omega
    have diff : k-i.val≠0 := by omega
    have total : k-i.val+i.val=k := by omega
    rw [ite_eq_left le,normal_polynomial_coeff]
    by_cases high : k≤10
    · simp [normalJet,diff,total,high,show 5≤k by omega]
    · simp [normalJet,diff,total,high]

/-- Matrix of truncated exponential series at the products of row and column labels. -/
@[expose] noncomputable def expPolynomial (p c : Fin 5 → K) :
    Matrix (Fin 5) (Fin 5) K[X] :=
  fun i j => ∑ k ∈ Finset.range 11, C (invFact k*(p i*c j)^k)*X^k

theorem exp_polynomial_coeff (p c : Fin 5 → K) (i j : Fin 5) (k : ℕ) :
    (expPolynomial p c i j).coeff k =
      if k≤10 then invFact k*(p i*c j)^k else 0 := by
  unfold expPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : k≤10
  · rw [ite_eq_left h,Finset.sum_eq_single k]
    · simp
    · intro z _ ne
      simp [Ne.symm ne]
    · simp [Finset.mem_range,show k<11 by omega]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro z hz
    have ne : k≠z := by have := Finset.mem_range.mp hz; omega
    simp [ne]

/-- The actual Vandermonde matrices as polynomial constant matrices. -/
@[expose] noncomputable def vanderC (p : Fin 5 → K) : Matrix (Fin 5) (Fin 5) K[X] :=
  (Matrix.vandermonde p).map C

/-- Actual matrix factorization by coefficient comparison.
It directly uses the genuine monic remainder identities. -/
theorem exp_polynomial_factor (u v : FiveCode) (p c : Fin 5 → K)
    (hp : ∀ i, (p i)^5=u.e1*(p i)^4-u.e2*(p i)^3+
      u.e3*(p i)^2-u.e4*p i+u.e5)
    (hc : ∀ j, (c j)^5=v.e1*(c j)^4-v.e2*(c j)^3+
      v.e3*(c j)^2-v.e4*c j+v.e5) :
    expPolynomial p c = vanderC p * rowShifted u v * (vanderC c).transpose := by
  ext i j k
  rw [exp_polynomial_coeff]
  have read : (vanderC p * rowShifted u v * (vanderC c).transpose) i j =
      ∑ l : Fin 5, ∑ m : Fin 5,
        C ((p i)^m.val)*rowShifted u v m l*C ((c j)^l.val) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Matrix.mul_apply,Finset.sum_mul]; rfl
  rw [read,finsetSum_coeff]
  simp_rw [finsetSum_coeff,Polynomial.coeff_mul_C,Polynomial.coeff_C_mul,shifted_coeff_read]
  by_cases hk : k≤10
  · rw [ite_eq_left hk]
    simp only [hk,ite_true,mul_pow]
    symm
    calc
      _ = invFact k *
        (∑ m : Fin 5, remAt u k m.val*(p i)^m.val) *
        (∑ l : Fin 5, remAt v k l.val*(c j)^l.val) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.mul_sum,Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro m _
          ring
      _ = _ := by rw [rem_power_sum u (p i) (hp i),
        rem_power_sum v (c j) (hc j)]; ring
  · rw [ite_eq_right hk]
    simp [hk]

theorem row_shifted_det (u v : FiveCode) :
    (rowShifted u v).det = X^10 * (normalPolynomial (remAt u) (remAt v)).det := by
  have eq : rowShifted u v =
      Matrix.diagonal (fun i : Fin 5 => (X : K[X])^i.val) *
        normalPolynomial (remAt u) (remAt v) := by
    ext i j
    simp [rowShifted,Matrix.diagonal_mul]
  rw [eq,Matrix.det_mul,Matrix.det_diagonal]
  congr 1
  simp [Fin.prod_univ_succ,pow_add]; ring

/-- The actual exponential-polynomial determinant has common grade ten.
Its remaining polynomial is the genuine normalized determinant. -/
theorem exp_det_grade (u v : FiveCode) (p c : Fin 5 → K)
    (hp : ∀ i, (p i)^5=u.e1*(p i)^4-u.e2*(p i)^3+
      u.e3*(p i)^2-u.e4*p i+u.e5)
    (hc : ∀ j, (c j)^5=v.e1*(c j)^4-v.e2*(c j)^3+
      v.e3*(c j)^2-v.e4*c j+v.e5) :
    (expPolynomial p c).det =
      C ((Matrix.vandermonde p).det*(Matrix.vandermonde c).det) *
        X^10 * (normalPolynomial (remAt u) (remAt v)).det := by
  rw [exp_polynomial_factor u v p c hp hc,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_transpose,row_shifted_det]
  unfold vanderC
  rw [map_mul,RingHom.map_det,RingHom.map_det,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply]
  ring

end RF.Central11.W8Nested
