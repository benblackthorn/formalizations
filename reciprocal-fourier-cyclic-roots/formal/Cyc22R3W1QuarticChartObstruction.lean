module

public import Cyc22R3W1QuarticDenominator

public section

/-! Coefficient-only obstruction in either supplied normalized three-hole chart. The denominator
identity gives a descending recurrence on degrees 8 to 2. Matching the top square coefficients
determines each quartic coefficient without enumerating signs. The final contradictions use the
AP coefficient of X² and the non-AP coefficient of X³, respectively. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Polynomial

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem c22R3W1_quadratic_mul_coeff (P : Polynomial (ZMod 11))
    (s t : ZMod 11) (n : ℕ) :
    (((X ^ 2 - C s * X + C t) * P).coeff (n + 2)) =
      P.coeff n - s * P.coeff (n + 1) + t * P.coeff (n + 2) := by
  have hX : (X * P).coeff (n + 2) = P.coeff (n + 1) := by
    simpa only [Nat.add_assoc] using Polynomial.coeff_X_mul P (n + 1)
  simp only [add_mul, sub_mul, Polynomial.coeff_add, Polynomial.coeff_sub, mul_assoc,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul, hX]

private theorem c22R3W1_quadratic_quotient_coeff (P : Polynomial (ZMod 11)) (s t : ZMod 11)
    (hDenom : (X ^ 2 - C s * X + C t) * P = X ^ 10 - 1) (n : ℕ) :
    P.coeff n = (if n = 8 then 1 else 0) + s * P.coeff (n + 1) - t * P.coeff (n + 2) := by
  have h := congrArg (fun Q : Polynomial (ZMod 11) => Q.coeff (n + 2)) hDenom
  have hOne : (1 : Polynomial (ZMod 11)).coeff (n + 2) = 0 := by
    rw [← Polynomial.C_1, Polynomial.coeff_C, ite_eq_right (by omega)]
  have hIndex : n + 2 = 10 ↔ n = 8 := by omega
  simp only [c22R3W1_quadratic_mul_coeff, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, hOne, sub_zero, hIndex] at h
  calc
    _ = (P.coeff n - s * P.coeff (n + 1) + t * P.coeff (n + 2)) +
        s * P.coeff (n + 1) - t * P.coeff (n + 2) := by ring
    _ = _ := by rw [h]

theorem c22R3W1_progression_quotient_coefficients :
    let P := c22R3W1NonoverlapRootPolynomial 0 (-1) 1
    P.coeff 7 = 0 ∧ P.coeff 6 = 1 ∧ P.coeff 5 = 0 ∧ P.coeff 4 = 1 ∧ P.coeff 2 = 1 := by
  intro P
  have hDeg : P.natDegree = 8 :=
    (c22R3W1_nonoverlapRootPolynomial_monic_degree 0 (-1) 1
      (by decide) (by decide) (by decide)).2
  have h9 : P.coeff 9 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hDeg]; decide)
  have h10 : P.coeff 10 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hDeg]; decide)
  have hDenom : (X ^ 2 - C (0 : ZMod 11) * X + C (-1 : ZMod 11)) * P = X ^ 10 - 1 := by
    simpa only [map_zero, map_neg, map_one, zero_mul, neg_zero, add_zero, sub_eq_add_neg] using
      c22R3W1_progression_denominator
  have hRec := c22R3W1_quadratic_quotient_coeff P 0 (-1) hDenom
  have h8 : P.coeff 8 = 1 := by rw [hRec 8, h9, h10]; decide
  have h7 : P.coeff 7 = 0 := by rw [hRec 7, h8, h9]; decide
  have h6 : P.coeff 6 = 1 := by rw [hRec 6, h7, h8]; decide
  have h5 : P.coeff 5 = 0 := by rw [hRec 5, h6, h7]; decide
  have h4 : P.coeff 4 = 1 := by rw [hRec 4, h5, h6]; decide
  have h3 : P.coeff 3 = 0 := by rw [hRec 3, h4, h5]; decide
  have h2 : P.coeff 2 = 1 := by rw [hRec 2, h3, h4]; decide
  exact ⟨h7, h6, h5, h4, h2⟩

theorem c22R3W1_nonprogression_quotient_coefficients :
    let P := c22R3W1NonoverlapRootPolynomial 0 1 3
    P.coeff 7 = 4 ∧ P.coeff 6 = 2 ∧ P.coeff 5 = 7 ∧ P.coeff 4 = 0 ∧ P.coeff 3 = 1 := by
  intro P
  have hDeg : P.natDegree = 8 :=
    (c22R3W1_nonoverlapRootPolynomial_monic_degree 0 1 3 (by decide) (by decide) (by decide)).2
  have h9 : P.coeff 9 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hDeg]; decide)
  have h10 : P.coeff 10 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hDeg]; decide)
  have hRec := c22R3W1_quadratic_quotient_coeff P 4 3 c22R3W1_nonprogression_denominator
  have h8 : P.coeff 8 = 1 := by rw [hRec 8, h9, h10]; decide
  have h7 : P.coeff 7 = 4 := by rw [hRec 7, h8, h9]; decide
  have h6 : P.coeff 6 = 2 := by rw [hRec 6, h7, h8]; decide
  have h5 : P.coeff 5 = 7 := by rw [hRec 5, h6, h7]; decide
  have h4 : P.coeff 4 = 0 := by rw [hRec 4, h5, h6]; decide
  have h3 : P.coeff 3 = 1 := by rw [hRec 3, h4, h5]; decide
  exact ⟨h7, h6, h5, h4, h3⟩

private theorem c22R3W1_cancel_two_at_offset {s x y z : ZMod 11}
    (hx : s + 2 * x = z) (hy : s + 2 * y = z) : x = y :=
  mul_left_cancel₀ (by decide : (2 : ZMod 11) ≠ 0) (add_left_cancel (hx.trans hy.symm))

theorem c22R3W1_progression_not_quartic_square (a b c d k : ZMod 11) :
    c22R3W1NonoverlapRootPolynomial 0 (-1) 1 ≠ (c22R3W1MonicQuartic a b c d) ^ 2 - C k := by
  intro h
  obtain ⟨h7, h6, h5, h4, h2⟩ := c22R3W1_progression_quotient_coefficients
  obtain ⟨q7, q6, q5, q4, _, q2⟩ := c22R3W1_quartic_square_coefficients a b c d k
  rw [← h] at q7 q6 q5 q4 q2
  have ha : a = 0 := c22R3W1_cancel_two_at_offset (s := 0) (z := 0)
    (by simpa only [zero_add] using q7.symm.trans h7) (by decide)
  have hb : b = 6 := c22R3W1_cancel_two_at_offset (s := 0) (z := 1)
    (by simpa [ha] using q6.symm.trans h6) (by decide)
  have hc : c = 0 := c22R3W1_cancel_two_at_offset (s := 0) (z := 0)
    (by simpa [ha] using q5.symm.trans h5) (by decide)
  have hd : d = 10 := c22R3W1_cancel_two_at_offset (s := (6 : ZMod 11) ^ 2) (z := 1)
    (by simpa only [ha, hb, hc, mul_zero, zero_mul, add_zero] using q4.symm.trans h4)
    (by decide)
  have hBad := q2.symm.trans h2
  rw [hc, hb, hd] at hBad
  exact (by decide : ¬ ((0 : ZMod 11) ^ 2 + 2 * 6 * 10 = 1)) hBad

theorem c22R3W1_nonprogression_not_quartic_square (a b c d k : ZMod 11) :
    c22R3W1NonoverlapRootPolynomial 0 1 3 ≠ (c22R3W1MonicQuartic a b c d) ^ 2 - C k := by
  intro h
  obtain ⟨h7, h6, h5, h4, h3⟩ := c22R3W1_nonprogression_quotient_coefficients
  obtain ⟨q7, q6, q5, q4, q3, _⟩ := c22R3W1_quartic_square_coefficients a b c d k
  rw [← h] at q7 q6 q5 q4 q3
  have ha : a = 2 := c22R3W1_cancel_two_at_offset (s := 0) (z := 4)
    (by simpa only [zero_add] using q7.symm.trans h7) (by decide)
  have hb : b = 10 := c22R3W1_cancel_two_at_offset (s := (2 : ZMod 11) ^ 2) (z := 2)
    (by simpa only [ha] using q6.symm.trans h6) (by decide)
  have hc : c = 0 := c22R3W1_cancel_two_at_offset (s := (2 : ZMod 11) * 2 * 10) (z := 7)
    (by simpa only [ha, hb] using q5.symm.trans h5) (by decide)
  have hd : d = 5 := c22R3W1_cancel_two_at_offset (s := (10 : ZMod 11) ^ 2 + 2 * 2 * 0) (z := 0)
    (by simpa only [ha, hb, hc] using q4.symm.trans h4) (by decide)
  have hBad := q3.symm.trans h3
  rw [ha, hd, hb, hc] at hBad
  exact (by decide : ¬ ((2 : ZMod 11) * 2 * 5 + 2 * 10 * 0 = 1)) hBad

/-- Either already supplied chart excludes the supplied monic quartic
square minus a constant. No existence of a chart is asserted. -/
theorem c22R3W1_not_quartic_square_of_supplied_chart (P : Polynomial (ZMod 11))
    (hChart : P = c22R3W1NonoverlapRootPolynomial 0 (-1) 1 ∨
      P = c22R3W1NonoverlapRootPolynomial 0 1 3) (a b c d k : ZMod 11) :
    P ≠ (c22R3W1MonicQuartic a b c d) ^ 2 - C k := by
  rcases hChart with h | h
  · rw [h]
    exact c22R3W1_progression_not_quartic_square a b c d k
  · rw [h]
    exact c22R3W1_nonprogression_not_quartic_square a b c d k

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
