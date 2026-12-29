module

public import Cyc22RankTwentyTwoPlaneCrossProducts
public import Mathlib.Basic.Complex.Basic

public section

/-! The retained center contributes the constant 1 in every entry. The Gaussian scalar satisfies
κ²=−11, so is purely imaginary and not zero. A vanishing 2×2 minor separates into equality of
the sum and product of the integer entries on its two diagonals. All such diagonal equalities
force the sign grid to be constant along each row or along each column. The original coefficient
plane and its annihilating rows are still explicit inputs. This does not normalize or change the
dimension of an actual plane, prove the Fourier-to-matrix attachment, or use the earlier cap-ten
missing-frequency/sum-zero hypothesis. No rank exclusion, scan, data, or build. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22Rank20_gauss_square_re_zero_im_ne_zero
    (kappa : ℂ) (hSquare : kappa^2 = -(11 : ℂ)) :
    kappa.re = 0 ∧ kappa.im ≠ 0 := by
  have hRe : kappa.re*kappa.re-kappa.im*kappa.im = -(11 : ℝ) := by
    simpa only [pow_two,Complex.mul_re,Complex.neg_re,Complex.re_ofNat] using
      congrArg Complex.re hSquare
  have hIm : kappa.re*kappa.im+kappa.im*kappa.re = 0 := by
    simpa only [pow_two,Complex.mul_im,Complex.neg_im,Complex.im_ofNat,neg_zero] using
      congrArg Complex.im hSquare
  have hNonzero : kappa.im ≠ 0 := by
    intro h
    simp only [h,mul_zero,sub_zero] at hRe
    nlinarith only [hRe,sq_nonneg kappa.re]
  have hTwice : (2 : ℝ)*(kappa.re*kappa.im) = 0 := calc
    _ = kappa.re*kappa.im+kappa.im*kappa.re := by ring
    _ = 0 := hIm
  have hProd : kappa.re*kappa.im = 0 := (mul_eq_zero.mp hTwice).resolve_left two_ne_zero
  exact ⟨(mul_eq_zero.mp hProd).resolve_right hNonzero,hNonzero⟩

/-- One exact entry, including the real unit from the retained
center and the given integer character value. -/
@[expose] def c22Rank20PaleyEntry (kappa : ℂ) (a : ℤ) : ℂ := 1 + kappa * (a : ℂ)

private theorem c22Rank20_paleyEntry_re (kappa : ℂ) (h : kappa.re = 0) (a : ℤ) :
    (c22Rank20PaleyEntry kappa a).re = 1 := by
  simp only [c22Rank20PaleyEntry,Complex.add_re,Complex.one_re,Complex.mul_re,
    Complex.intCast_re,Complex.intCast_im,h,zero_mul,mul_zero,sub_zero,add_zero]

private theorem c22Rank20_paleyEntry_im (kappa : ℂ) (a : ℤ) :
    (c22Rank20PaleyEntry kappa a).im = kappa.im * (a : ℝ) := by
  simp only [c22Rank20PaleyEntry,Complex.add_im,Complex.one_im,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,mul_zero,zero_add]

/-- Exact diagonal multiset equality in integer, not residual,
characters: (a,d) equals (b,c) in one of the two orders. -/
theorem c22Rank20_paleyMinor_diagonal_orders
    (kappa : ℂ) (hSquare : kappa^2 = -(11 : ℂ)) (a b c d : ℤ)
    (hMinor : c22Rank20PaleyEntry kappa a * c22Rank20PaleyEntry kappa d =
      c22Rank20PaleyEntry kappa b * c22Rank20PaleyEntry kappa c) :
    (a = b ∧ d = c) ∨ (a = c ∧ d = b) := by
  obtain ⟨hr,hi⟩ := c22Rank20_gauss_square_re_zero_im_ne_zero kappa hSquare
  have hRP (x y : ℤ) :
      (c22Rank20PaleyEntry kappa x * c22Rank20PaleyEntry kappa y).re =
        1-kappa.im^2*((x : ℝ)*(y : ℝ)) := by
    rw [Complex.mul_re,c22Rank20_paleyEntry_re kappa hr x,c22Rank20_paleyEntry_re kappa hr y,
      c22Rank20_paleyEntry_im kappa x,c22Rank20_paleyEntry_im kappa y]
    ring
  have hIP (x y : ℤ) :
      (c22Rank20PaleyEntry kappa x * c22Rank20PaleyEntry kappa y).im =
        kappa.im*((x : ℝ)+(y : ℝ)) := by
    rw [Complex.mul_im,c22Rank20_paleyEntry_re kappa hr x,c22Rank20_paleyEntry_re kappa hr y,
      c22Rank20_paleyEntry_im kappa x,c22Rank20_paleyEntry_im kappa y]
    ring
  have hImEq := (hIP a d).symm.trans ((congrArg Complex.im hMinor).trans (hIP b c))
  have hSumReal := mul_left_cancel₀ hi hImEq
  have hSumCast : ((a+d : ℤ) : ℝ) = ((b+c : ℤ) : ℝ) := by
    simpa only [Int.cast_add] using hSumReal
  have hSum : a+d=b+c := Int.cast_injective hSumCast
  have hReEq := (hRP a d).symm.trans ((congrArg Complex.re hMinor).trans (hRP b c))
  have hPmul : kappa.im^2*((a : ℝ)*(d : ℝ)) = kappa.im^2*((b : ℝ)*(c : ℝ)) := by
    simpa only [sub_sub_cancel] using congrArg (fun z : ℝ => 1-z) hReEq
  have hProdReal := mul_left_cancel₀ (pow_ne_zero 2 hi) hPmul
  have hProdCast : ((a*d : ℤ) : ℝ) = ((b*c : ℤ) : ℝ) := by
    simpa only [Int.cast_mul] using hProdReal
  have hProd : a*d=b*c := Int.cast_injective hProdCast
  have hFactor : (a-b)*(a-c)=0 := calc
    _ = a^2-(b+c)*a+b*c := by ring
    _ = a^2-(a+d)*a+a*d := by rw [← hSum,← hProd]
    _ = 0 := by ring
  rcases mul_eq_zero.mp hFactor with hAB | hAC
  · have h : a=b := sub_eq_zero.mp hAB
    exact Or.inl ⟨h,by omega⟩
  · have h : a=c := sub_eq_zero.mp hAC
    exact Or.inr ⟨h,by omega⟩

/-- Any retained real-plus-Gauss matrix annihilating the same
two-dimensional plane has rowwise-constant or columnwise-constant
integer character entries. No particular label grid is assumed. -/
theorem c22Rank20_paleyGrid_constant_axis_of_twoPlane
    {R : Type*} (chi : R → Fin 3 → ℤ)
    (kappa : ℂ) (hSquare : kappa^2 = -(11 : ℂ))
    (P : Submodule ℂ (Fin 3 → ℂ)) (hDim : 2 ≤ Module.finrank ℂ P)
    (hAnnihilates : ∀ c ∈ P, ∀ r : R,
      (∑ j : Fin 3, c j * c22Rank20PaleyEntry kappa (chi r j)) = 0) :
    (∀ r i j, chi r i = chi r j) ∨ (∀ r s j, chi r j = chi s j) := by
  classical
  have hr := (c22Rank20_gauss_square_re_zero_im_ne_zero kappa hSquare).1
  have hDiag (r s : R) (i j : Fin 3) :
      (chi r i = chi r j ∧ chi s j = chi s i) ∨
        (chi r i = chi s i ∧ chi s j = chi r j) := by
    have hPivot : c22Rank20PaleyEntry kappa (chi r i) ≠ 0 := by
      intro h
      have he := congrArg Complex.re h
      rw [c22Rank20_paleyEntry_re kappa hr,Complex.zero_re] at he
      exact one_ne_zero he
    have hMinor := c22Rank20_crossProduct_eq_of_twoPlane
      (fun j => c22Rank20PaleyEntry kappa (chi r j))
      (fun j => c22Rank20PaleyEntry kappa (chi s j)) P hDim i j hPivot
      (fun c hc => hAnnihilates c hc r) (fun c hc => hAnnihilates c hc s)
    exact c22Rank20_paleyMinor_diagonal_orders kappa hSquare _ _ _ _ hMinor
  by_cases hUnequal : ∃ r : R, ∃ i j : Fin 3, chi r i ≠ chi r j
  · obtain ⟨r,i,j,hNe⟩ := hUnequal
    have agree (s : R) (u v : Fin 3) (h : chi r u ≠ chi r v) :
        chi r u = chi s u ∧ chi r v = chi s v := by
      rcases hDiag r s u v with hBad | hGood
      · exact (h hBad.1).elim
      · exact ⟨hGood.1,hGood.2.symm⟩
    have hCol (s : R) (v : Fin 3) : chi r v = chi s v := by
      by_cases h : chi r i = chi r v
      · exact (agree s v j (fun hEq => hNe (h.trans hEq))).1
      · exact (agree s i v h).2
    exact Or.inr (fun s t v => (hCol s v).symm.trans (hCol t v))
  · refine Or.inl ?_
    intro r i j
    by_contra h
    exact hUnequal ⟨r,i,j,h⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
