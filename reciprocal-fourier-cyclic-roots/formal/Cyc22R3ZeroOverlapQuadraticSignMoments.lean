module

public import Cyc22R3ZeroOverlapQuotientShape
public import Mathlib.FieldTheory.Finite.Basic

public section

/-! Exact scalar quadratic-sign moments on the eleven unchanged keys. The sole missing key is m
and the moments use (x−m)^d. The sign is the signed integer lift of the fifth power, including
zero at m. For a common scalar epsilon the moments are zero unless 10 divides d+5; at degree
five the moment is −epsilon. The (4,5,6) Hankel minor is then −epsilon² and is not zero when
epsilon is nonzero. The quotient adapter uses only a supplied pointwise signed relation of the
reduced polynomials and the nonzero constant quotient. No inference from reduced equality to an
original channel zero, no actual Hankel rank-one premise, no Gauss convolution/zero count, and
no overlap-one claim. The canonical k10 w=0 proof uses the actual sign/convolution step
separately. -/

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem c22_r3_eq_one_or_neg_one_of_sq_eq_one (a : ZMod 11) (h : a^2 = 1) :
    a = 1 ∨ a = -1 := by
  have hProduct : (a-1)*(a+1) = 0 := by
    calc
      _ = a^2-1 := by ring
      _ = 0 := by rw [h,sub_self]
  rcases mul_eq_zero.mp hProduct with hMinus | hPlus
  · exact Or.inl (sub_eq_zero.mp hMinus)
  · right
    calc
      a = (a+1)-1 := by simp
      _ = -1 := by rw [hPlus,zero_sub]

/-- Integer signs, not a lift by the least nonnegative residue. -/
@[expose] def c22R3QuadraticSign (t : ZMod 11) : ℤ :=
  if t = 0 then 0 else if t^5 = 1 then 1 else -1

theorem c22_r3_quadraticSign_cast (t : ZMod 11) :
    (c22R3QuadraticSign t : ZMod 11) = t^5 := by
  by_cases ht : t = 0
  · simp [c22R3QuadraticSign,ht]
  have hPower : t^(10 : ℕ) = 1 := ZMod.pow_card_sub_one_eq_one ht
  have hSquare : (t^5)^2 = 1 := by rw [← pow_mul]; exact hPower
  rcases c22_r3_eq_one_or_neg_one_of_sq_eq_one (t^5) hSquare with h | h
  · calc
      _ = ((1 : ℤ) : ZMod 11) := by rw [c22R3QuadraticSign,ite_eq_right ht,ite_eq_left h]
      _ = t^5 := by simpa only [Int.cast_one] using h.symm
  · have hn : t^5 ≠ 1 := by
      rw [h]
      decide
    calc
      _ = ((-1 : ℤ) : ZMod 11) := by rw [c22R3QuadraticSign,ite_eq_right ht,ite_eq_right hn]
      _ = t^5 := by simpa only [Int.cast_neg,Int.cast_one] using h.symm

/-- Read the scalar sign obtained by cancellation of the nonzero
constant quotient B. The missing site is assigned zero in sigma. -/
theorem c22_r3_quotient_ratio_quadraticSign (m : ZMod 11)
    (A B : Polynomial (ZMod 11)) (alpha beta : ZMod 11) (hAlpha : alpha ≠ 0) (hBeta : beta ≠ 0)
    (hA : A = Polynomial.C alpha * (Polynomial.X - Polynomial.C m)^5)
    (hB : B = Polynomial.C beta) (hSquares : beta^2 = alpha^2)
    (sigma : ZMod 11 → ZMod 11) (hMissing : sigma m = 0)
    (hRelation : ∀ x ≠ m, A.eval x = sigma x * B.eval x) :
    (alpha/beta = 1 ∨ alpha/beta = -1) ∧
      ∀ x, sigma x = (alpha/beta) * (c22R3QuadraticSign (x-m) : ZMod 11) := by
  have hSquare : (alpha/beta)^2 = 1 := by
    rw [div_pow,hSquares,div_self (pow_ne_zero 2 hAlpha)]
  refine ⟨c22_r3_eq_one_or_neg_one_of_sq_eq_one _ hSquare,?_⟩
  intro x
  rw [c22_r3_quadraticSign_cast]
  by_cases hx : x = m
  · rw [hx,hMissing,sub_self,zero_pow (by decide : (5 : ℕ) ≠ 0),mul_zero]
  · have h := hRelation x hx
    rw [hA,hB] at h
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
      Polynomial.eval_X,Polynomial.eval_C] at h
    calc
      sigma x = (alpha * (x-m)^5) / beta := (eq_div_iff hBeta).mpr h.symm
      _ = _ := by simp only [div_eq_mul_inv]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
