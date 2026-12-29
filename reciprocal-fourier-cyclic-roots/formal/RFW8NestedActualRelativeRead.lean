module

public import RFW8NestedActualCodes
public import RFW8NestedPureNecessary
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace RF.Central11.W8Nested

open Polynomial
open scoped BigOperators
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
  (w8NestedAnalyticSum)

theorem scalar_exp_coeff (b : K) (k : ℕ) :
    (scalarExp b).coeff k = if k<11 then invFact k*b^k else 0 := by
  unfold scalarExp
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k<11
  · rw [ite_eq_left hk,Finset.sum_eq_single k]
    · simp
    · intro i _ ne
      simp [Ne.symm ne]
    · simp [Finset.mem_range,hk]
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro i hi
    have ne : k≠i := by have := Finset.mem_range.mp hi; omega
    simp [ne]

/-- Normalized sine/exponential coefficient on arbitrary actual row and
column quintic codes. This precedes the leading-coefficient cancellation. -/
@[expose] def relativeCore (u v : FiveCode) (b : K) (r : ℕ) : K :=
  H u v r +
    (if 2≤r then 2*b^2*H u v (r-2) else 0) +
    (if 4≤r then 10*b^4*H u v (r-4) else 0) +
    (if 6≤r then 6*b^6*H u v (r-6) else 0)

private theorem sine_convolution (P : K[X]) (D : ℕ → K)
    (coeffs : ∀ i : Fin 7, P.coeff i.val = 6*D i.val) (h b : K) (r : Fin 7) :
    (formalSine h b*P).coeff (r.val+1) = 2*6*(b-h)*
        (D r.val +
        (if 2≤r.val then 2*(b-h)^2*D (r.val-2) else 0) +
        (if 4≤r.val then 10*(b-h)^4*D (r.val-4) else 0) +
        (if 6≤r.val then 6*(b-h)^6*D (r.val-6) else 0)) := by
  have coeff (i : ℕ) (hi : i < 7) : P.coeff i = 6*D i := coeffs ⟨i,hi⟩
  have d0 := coeff 0 (by decide)
  have d1 := coeff 1 (by decide)
  have d2 := coeff 2 (by decide)
  have d3 := coeff 3 (by decide)
  have d4 := coeff 4 (by decide)
  have d5 := coeff 5 (by decide)
  have d6 := coeff 6 (by decide)
  fin_cases r <;>
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    simp [Finset.sum_range_succ,formalSine,scalar_exp_coeff,
      invFact,d0,d1,d2,d3,d4,d5,d6] <;> ring

/-- Finite coefficient convolution of the symbolic normalized determinant
with the actual sine polynomial. The leading factor is 2*6. -/
theorem sine_normal_coeff (u v : FiveCode) (h b : K) (r : Fin 7) :
    (formalSine h b*(normalPolynomial (remAt u) (remAt v)).det).coeff (r.val+1) =
      2*6*(b-h)*relativeCore u v (b-h) r.val := by
  unfold relativeCore
  exact sine_convolution _ (H u v) (normalized_det_coefficient u v) h b r

/-- Appending the fifth key gives the actual Vandermonde factor
prod(v-c_j). The finite index equalities are literal order sets only. -/
private theorem vander_four_product (c : Fin 4 → K) :
    (Matrix.vandermonde c).det =
      (c 1-c 0)*(c 2-c 0)*(c 3-c 0)*(c 2-c 1)*(c 3-c 1)*(c 3-c 2) := by
  have h0 : (Finset.Ioi (0:Fin 4))={1,2,3} := by decide
  have h1 : (Finset.Ioi (1:Fin 4))={2,3} := by decide
  have h2 : (Finset.Ioi (2:Fin 4))={3} := by decide
  have h3 : (Finset.Ioi (3:Fin 4))=∅ := by decide
  simp [Matrix.det_vandermonde,Fin.prod_univ_succ,h0]; ring

private theorem vander_five_product (p : Fin 5 → K) :
    (Matrix.vandermonde p).det =
      (p 1-p 0)*(p 2-p 0)*(p 3-p 0)*(p 4-p 0)*
      (p 2-p 1)*(p 3-p 1)*(p 4-p 1)*(p 3-p 2)*(p 4-p 2)*(p 4-p 3) := by
  have h0 : (Finset.Ioi (0:Fin 5))={1,2,3,4} := by decide
  have h1 : (Finset.Ioi (1:Fin 5))={2,3,4} := by decide
  have h2 : (Finset.Ioi (2:Fin 5))={3,4} := by decide
  have h3 : (Finset.Ioi (3:Fin 5))={4} := by decide
  have h4 : (Finset.Ioi (4:Fin 5))=∅ := by decide
  simp [Matrix.det_vandermonde,Fin.prod_univ_succ,h0]; ring

theorem append_vander_read (c : Fin 4 → K) (b : K) :
    (Matrix.vandermonde (appendKey c b)).det =
      (Matrix.vandermonde c).det*quarticEval (actualFour c) b := by
  rw [vander_five_product,vander_four_product,quartic_eval_product]
  have step (i : Fin 4) : appendKey c b i.castSucc = c i := Fin.lastCases_castSucc ..
  have last : appendKey c b (Fin.last 4) = b := Fin.lastCases_last ..
  have s0 : appendKey c b 0 = c 0 := step 0
  have s1 : appendKey c b 1 = c 1 := step 1
  have s2 : appendKey c b 2 = c 2 := step 2
  have s3 : appendKey c b 3 = c 3 := step 3
  have s4 : appendKey c b 4 = b := last
  rw [s0,s1,s2,s3,s4]
  simp [Fin.prod_univ_succ]
  ring

theorem formal_term_relative (p : Fin 5 → K) (c : Fin 4 → K) (h b : K) (r : Fin 7) :
    (formalSine h b*(expPolynomial p (appendKey c b)).det).coeff (11+r.val) =
      ((Matrix.vandermonde p).det*(Matrix.vandermonde c).det) *
        (2*6*(b-h)*quarticEval (actualFour c) b *
          relativeCore (actualFive p) (actualAppend (actualFour c) b) (b-h) r.val) := by
  rw [exp_det_grade (actualFive p) (actualAppend (actualFour c) b) p (appendKey c b)
    (actual_five_root p) (appended_actual_root c b),append_vander_read]
  let g := (Matrix.vandermonde p).det*
    ((Matrix.vandermonde c).det*quarticEval (actualFour c) b)
  let N := (normalPolynomial (remAt (actualFive p))
    (remAt (actualAppend (actualFour c) b))).det
  have e : formalSine h b*(C g*X^10*N) =
      C g*(X^10*(formalSine h b*N)) := by ring
  change (formalSine h b*(C g*X^10*N)).coeff (11+r.val)=_
  rw [e,coeff_C_mul,show 11+r.val=(r.val+1)+10 by omega,coeff_X_pow_mul]
  change g*(formalSine h b*(normalPolynomial (remAt (actualFive p))
    (remAt (actualAppend (actualFour c) b))).det).coeff (r.val+1)=_
  rw [sine_normal_coeff]
  unfold g
  ring

theorem formal_signed_relative (p : Fin 5 → K) (c : Fin 4 → K) (h : K) (r : Fin 7) :
    (formalSigned p c h).coeff (11+r.val) =
      (2*6*((Matrix.vandermonde p).det*(Matrix.vandermonde c).det)) *
        (((-1-h)*quarticEval (actualFour c) (-1) *
          relativeCore (actualFive p) (actualAppend (actualFour c) (-1)) (-1-h) r.val) +
        ((1-h)*quarticEval (actualFour c) 1 *
          relativeCore (actualFive p) (actualAppend (actualFour c) 1) (1-h) r.val)) := by
  unfold formalSigned
  rw [coeff_add,formal_term_relative,formal_term_relative]
  ring

/-- Actual leading equation and all seven retained normalized jets:
the analytic zero at the supplied primitive root, literal row/column
injectivity and actual omitted endpoint exclusions are sufficient. -/
theorem actual_relative_zero {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (p : Fin 5 → K) (c : Fin 4 → K) (h : K)
    (hp : Function.Injective p) (hc : Function.Injective c)
    (h1 : h≠1) (avoid : ∀ i, c i≠1)
    (zero : w8NestedAnalyticSum w h p c=0) :
    let u := actualFour c
    u.e3 = -h*(1+u.e2+u.e4)-u.e1 ∧
      RelativeZero (actualFive p) u.e1 u.e2 u.e4 h := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let u := actualFour c
  have grade := actual_formal_signed_order hw p c h hp zero
  have ne : (2*6*((Matrix.vandermonde p).det*(Matrix.vandermonde c).det) : K)≠0 :=
    mul_ne_zero (by decide) (mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hp)
      (Matrix.det_vandermonde_ne_zero_iff.mpr hc))
  have read (r : Fin 7) :
      ((-1-h)*quarticEval u (-1) *
        relativeCore (actualFive p) (actualAppend u (-1)) (-1-h) r.val) +
      ((1-h)*quarticEval u 1 *
        relativeCore (actualFive p) (actualAppend u 1) (1-h) r.val)=0 := by
    have e := X_pow_dvd_iff.mp grade (11+r.val) (by have := r.isLt; omega)
    rw [formal_signed_relative] at e
    exact (mul_eq_zero.mp e).resolve_left ne
  have leading : (-1-h)*quarticEval u (-1)+(1-h)*quarticEval u 1=0 := by
    simpa [relativeCore,H] using read (0 : Fin 7)
  have lead : u.e3 = -h*(1+u.e2+u.e4)-u.e1 := by
    calc
      u.e3 = -h*(1+u.e2+u.e4)-u.e1+
        5*((-1-h)*quarticEval u (-1)+(1-h)*quarticEval u 1) := by
          unfold quarticEval
          have z : (11:K)=0 := by decide
          linear_combination (h*(1+u.e2+u.e4)+u.e1+u.e3)*z
      _ = _ := by rw [leading,mul_zero,add_zero]
  have fq : quarticEval u 1≠0 := by
    change quarticEval (actualFour c) 1≠0
    rw [quartic_eval_product]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact sub_ne_zero.mpr (Ne.symm (avoid i))
  have active : (1-h)*quarticEval u 1≠0 :=
    mul_ne_zero (sub_ne_zero.mpr (Ne.symm h1)) fq
  have opp : (-1-h)*quarticEval u (-1)=-((1-h)*quarticEval u 1) := by
    exact eq_neg_of_add_eq_zero_left leading
  have codes (b : K) : actualAppend u b=appended u.e1 u.e2 u.e4 h b := by
    unfold actualAppend appended
    rw [← lead]
  refine ⟨lead,?_⟩
  intro r
  have e := read r
  rw [opp,codes (-1),codes 1] at e
  have hdiff : ((1-h)*quarticEval u 1) *
      relativeDiff (actualFive p) u.e1 u.e2 u.e4 h r.val=0 := by
    calc
      _ = _ := by
        unfold relativeDiff T relativeCore
        ring
      _ = 0 := e
  exact (mul_eq_zero.mp hdiff).resolve_left active

end RF.Central11.W8Nested
end
