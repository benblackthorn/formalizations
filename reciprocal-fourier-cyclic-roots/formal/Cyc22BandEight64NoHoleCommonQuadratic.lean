module

public import Cyc22BandEight64NoHoleEqualMeanLiteralFactors
public import Cyc22PrimeInterpolation
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Support

public section

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

local notation "F₁₁" => ZMod 11

theorem linear_form (Q : F₁₁[X]) (hQ : Q.natDegree ≤ 1) :
    Q = C (Q.coeff 1) * X + C (Q.coeff 0) := by
  have h : Q.natDegree < 2 := Nat.lt_succ_of_le hQ
  conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' h]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  ring

/-- Even if both row polynomials have degree at most four, the
quotient is still common and its constant coefficient cannot vanish. -/
private theorem quotient_compare (a b c A e f s t u v : F₁₁) (D : F₁₁[X])
    (small : D.natDegree ≤ 1)
    (nz : s = 0 → t = 0 → u = 0 → v = 0 → False)
    (eq : D =
      (C u*X+C v) * (X^4 + C A*X^2 + C e*X + C f) -
      (C s*X+C t) * (X^4 + C a*X^2 - C b*X + C c)) :
    A = a := by
  have expand : D = C (u-s)*X^5 + C (v-t)*X^4 + C (u*A-s*a)*X^3 +
      C (v*A-t*a+u*e+s*b)*X^2 + C (u*f-s*c+v*e+t*b)*X + C (v*f-t*c) := by
    rw [eq]
    simp only [map_add,map_sub,map_mul]
    ring
  have read (k : ℕ) (hk : 1 < k) := (congrArg (fun p : F₁₁[X] => p.coeff k)
    expand).symm.trans (coeff_eq_zero_of_natDegree_lt (small.trans_lt hk))
  have hu : u = s := sub_eq_zero.mp (by
    simpa [coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,
      -map_add, -map_sub, -map_mul] using read 5 (by decide))
  have hv : v = t := sub_eq_zero.mp (by
    simpa [coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,
      -map_add, -map_sub, -map_mul] using read 4 (by decide))
  subst u
  subst v
  by_cases hs : s = 0
  · have ht : t ≠ 0 := fun h => nz hs h hs h
    apply mul_left_cancel₀ ht
    exact sub_eq_zero.mp (by
      simpa [hs,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,
      -map_add, -map_sub, -map_mul] using read 2 (by decide))
  · apply mul_left_cancel₀ hs
    exact sub_eq_zero.mp (by
      simpa [coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C,
      -map_add, -map_sub, -map_mul] using read 3 (by decide))

theorem common_quadratic (P N : Finset F₁₁) (a b c A e f : F₁₁)
    (readP : (∏ z ∈ P, (X-C z)) = X^4 + C a*X^2 - C b*X + C c)
    (readN : (∏ z ∈ N, (X-C z)) = X^4 + C A*X^2 + C e*X + C f)
    (p4 : P.card = 4) (n4 : N.card = 4)
    (G D : F₁₁[X]) (g5 : G.natDegree ≤ 5) (d1 : D.natDegree ≤ 1)
    (hp : ∀ z ∈ P, G.eval z = 0)
    (hn : ∀ z ∈ N, (G+D).eval z = 0) (nz : G = 0 → D = 0 → False) :
    A = a := by
  have hgd : (G+D).natDegree ≤ 5 :=
    (natDegree_add_le G D).trans (max_le g5 (d1.trans (by decide)))
  obtain ⟨Q,hQ,dQ⟩ := noHoleEqualMean_factor_literal_four P G hp g5 (by simp [p4])
  obtain ⟨R,hR,dR⟩ := noHoleEqualMean_factor_literal_four N (G+D) hn hgd (by simp [n4])
  rw [readP,linear_form Q dQ,mul_comm] at hQ
  rw [readN,linear_form R dR,mul_comm] at hR
  refine quotient_compare a b c A e f (Q.coeff 1) (Q.coeff 0) (R.coeff 1)
    (R.coeff 0) D d1 ?_ ?_
  · intro hs ht hu hv
    have hz : G = 0 := by simpa [hs,ht] using hQ
    exact nz hz (by simpa [hz,hu,hv] using hR)
  · rw [← hR,← hQ]
    ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
