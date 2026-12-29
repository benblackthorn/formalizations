module

public import Cyc22R3ZeroOverlapSquareDifference
public import Mathlib.Algebra.Polynomial.Degree.Operations

public section

/-! The scalar r=3,w=0 coefficient comparison, at the same missing key m. Compare leading
degree/coefficients first. If L is the fifth power about m with the same leading coefficient as
A, then (A−L)(A+L) has degree at most two. The factor A+L has degree five because its leading
coefficient is twice the nonzero coefficient of A. Thus A=L and B is constant and nonzero.
Neither the actual sign readback nor Gauss convolution is part of this lemma. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The exact quintic and nonzero constant forced by the square
difference, with the coefficient of the latter matching up to sign. -/
theorem c22_r3_zeroOverlap_quotient_shape (m : ZMod 11)
    (A B : Polynomial (ZMod 11)) (hA : A.natDegree ≤ 5) (hB : B.natDegree ≤ 1)
    (lam : ZMod 11) (hLamNe : lam ≠ 0)
    (hSquare : A^2 - B^2 = Polynomial.C lam * c22R3ExceptMissingPolynomial m) :
    ∃ alpha beta : ZMod 11,
      alpha ≠ 0 ∧ beta ≠ 0 ∧ A = Polynomial.C alpha * (Polynomial.X - Polynomial.C m)^5 ∧
      B = Polynomial.C beta ∧ lam = alpha^2 ∧ beta^2 = lam := by
  let Z : Polynomial (ZMod 11) := Polynomial.X - Polynomial.C m
  have hZdeg : Z.natDegree = 1 := Polynomial.natDegree_X_sub_C m
  have hZmonic : Z.Monic := Polynomial.monic_X_sub_C m
  have hZ10 : (Z^10).natDegree = 10 := by
    rw [Polynomial.natDegree_pow,hZdeg,Nat.mul_one]
  have hOneLt : (1 : Polynomial (ZMod 11)).natDegree < (Z^10).natDegree := by
    rw [Polynomial.natDegree_one,hZ10]
    decide
  have hGdeg : (c22R3ExceptMissingPolynomial m).natDegree = 10 := by
    change (Z^10 - 1).natDegree = 10
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt hOneLt).trans hZ10
  have hGmonic : (c22R3ExceptMissingPolynomial m).Monic := by
    change (Z^10 - 1).Monic
    exact (hZmonic.pow 10).sub_of_left (Polynomial.degree_lt_degree hOneLt)
  have hDegree : (A^2 - B^2).natDegree = 10 := by
    rw [hSquare,Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hLamNe) hGmonic.ne_zero,
      Polynomial.natDegree_C,hGdeg,Nat.zero_add]
  have hB2 : (B^2).natDegree ≤ 2 := Polynomial.natDegree_pow_le_of_le 2 hB
  have hAdeg : A.natDegree = 5 := by
    refine le_antisymm hA ?_
    by_contra h
    have hA4 : A.natDegree ≤ 4 := by omega
    have hA2Bound : (A^2).natDegree ≤ 8 := Polynomial.natDegree_pow_le_of_le 2 hA4
    have hCut : (A^2 - B^2).natDegree ≤ 8 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hA2Bound (hB2.trans (by decide)))
    omega
  have hA2 : (A^2).natDegree = 10 := by rw [Polynomial.natDegree_pow,hAdeg]
  let alpha := A.leadingCoeff
  have hAlpha : alpha ≠ 0 := by
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro h
    have hn := congrArg Polynomial.natDegree h
    rw [hAdeg,Polynomial.natDegree_zero] at hn
    omega
  have hLam : lam = alpha^2 := by
    have hLt : (B^2).natDegree < (A^2).natDegree := by omega
    have h := congrArg Polynomial.leadingCoeff hSquare
    rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree hLt),
      Polynomial.leadingCoeff_pow,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,
      hGmonic.leadingCoeff,mul_one] at h
    exact h.symm
  let L := Polynomial.C alpha * Z^5
  have hLlead : L.leadingCoeff = alpha := (hZmonic.pow 5).leadingCoeff_C_mul alpha
  have hLdeg : L.natDegree = 5 := by
    change (Polynomial.C alpha * Z^5).natDegree = 5
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr hAlpha) (hZmonic.pow 5).ne_zero,
      Polynomial.natDegree_C,Nat.zero_add,Polynomial.natDegree_pow,hZdeg,Nat.mul_one]
  have hA5 : A.coeff 5 = alpha := by
    simpa only [hAdeg] using (Polynomial.coeff_natDegree (p := A))
  have hL5' : L.coeff 5 = L.leadingCoeff := by
    simpa only [hLdeg] using (Polynomial.coeff_natDegree (p := L))
  have hL5 : L.coeff 5 = alpha := hL5'.trans hLlead
  have hSumCoeff : (A+L).coeff 5 ≠ 0 := by
    rw [Polynomial.coeff_add,hA5,hL5,← two_mul]
    exact mul_ne_zero (by decide : (2 : ZMod 11) ≠ 0) hAlpha
  have hSumNe : A+L ≠ 0 := by
    intro h
    exact hSumCoeff (by simp [h])
  have hSumDeg : (A+L).natDegree = 5 :=
    le_antisymm ((Polynomial.natDegree_add_le _ _).trans (max_le hA hLdeg.le))
      (Polynomial.le_natDegree_of_ne_zero hSumCoeff)
  have hLsq : L^2 = Polynomial.C lam * Z^10 := by
    change (Polynomial.C alpha * Z^5)^2 = Polynomial.C lam * Z^10
    rw [mul_pow,← Polynomial.C_pow,← pow_mul,← hLam]
  have hBalance : A^2 - B^2 = Polynomial.C lam * Z^10 - Polynomial.C lam := by
    simpa only [c22R3ExceptMissingPolynomial,Z,mul_sub,mul_one] using hSquare
  have hProd : (A-L)*(A+L) = B^2 - Polynomial.C lam := by
    calc
      _ = (A^2 - B^2) - L^2 + B^2 := by ring
      _ = _ := by rw [hBalance,hLsq]; ring
  have hProdDegree : (B^2 - Polynomial.C lam).natDegree ≤ 2 :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le hB2 (by simp))
  have hAL : A = L := by
    by_contra h
    have hDiffNe : A-L ≠ 0 := sub_ne_zero.mpr h
    have hTooLarge : (A-L).natDegree + 5 ≤ 2 := by
      calc
        _ = ((A-L)*(A+L)).natDegree := by
          rw [Polynomial.natDegree_mul hDiffNe hSumNe,hSumDeg]
        _ = (B^2 - Polynomial.C lam).natDegree := congrArg Polynomial.natDegree hProd
        _ ≤ 2 := hProdDegree
    omega
  have hBSquare : B^2 = Polynomial.C lam := by
    have h := hProd
    rw [hAL,sub_self,zero_mul] at h
    exact sub_eq_zero.mp h.symm
  have hBdeg : B.natDegree = 0 := by
    have h := congrArg Polynomial.natDegree hBSquare
    rw [Polynomial.natDegree_pow,Polynomial.natDegree_C] at h
    omega
  let beta := B.coeff 0
  have hBConstant : B = Polynomial.C beta := Polynomial.eq_C_of_natDegree_eq_zero hBdeg
  have hBetaSq : beta^2 = lam := by
    apply Polynomial.C_injective
    simpa only [hBConstant,Polynomial.C_pow] using hBSquare
  have hBeta : beta ≠ 0 := by
    intro h
    exact hLamNe (by simpa [h] using hBetaSq.symm)
  exact ⟨alpha,beta,hAlpha,hBeta,hAL,hBConstant,hLam,hBetaSq⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
