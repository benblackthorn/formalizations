module

public import BHP7ScalarPivot
public import BHP7OcticJoint

public section

/- Rows are original Cell first, then the remainder coefficient.
   This is not an evaluation stack at the four odd powers. -/
namespace Butson.EightGap.Spin.Octic

private theorem joint_cast_sum {I : Type} (s : Finset I) (f : I → ℤ) :
    ((∑ i ∈ s, f i : ℤ) : ℚ) = ∑ i ∈ s, (f i : ℚ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Int.cast_add, ih]

/-- Regard the integral joint coefficient matrix as a rational matrix. -/
def rationalAt {I L : Type} (M : Matrix I L ℤ) : Matrix I L ℚ :=
  Matrix.of fun i j => (M i j : ℚ)

theorem joint_pass {z : ℂ} (hz : IsPrimitiveRoot z 8) (A : Digits.Table) (b : Bool)
    {r d : ℕ} (e : (Fin r ⊕ Fin d) ≃ Cell) (ρ : Fin r → Cell × Fin (Nat.totient 8))
    (N : Matrix (Fin r) (Fin r) ℤ) (T : Matrix (Fin r) (Fin d) ℤ)
    (m : ℤ) (hm : (m : ℚ) ≠ 0)
    (pivot : ∀ i j, (∑ k, N i k * joint A b (ρ k) (Scaled.piv e j)) =
      if i = j then m else 0)
    (middle : ∀ i j, (∑ k, N i k * joint A b (ρ k) (Scaled.free e j)) = T i j)
    (schur : ∀ x j, m * joint A b x (Scaled.free e j) =
      ∑ i, joint A b x (Scaled.piv e i) * T i j) :
    (Scaled.ordered e ρ (rationalAt N) (m : ℚ)).Pass (Digits.jointRows A b) := by
  apply Scaled.scalar_pass (Digits.jointRows A b) e ρ
    (rationalAt N) (rationalAt T) (m : ℚ) hm
  · intro i j
    have h := congrArg (fun t : ℤ => (t : ℚ)) (pivot i j)
    by_cases eq : i = j
    · simpa only [ite_eq_left eq, joint_cast_sum, Int.cast_mul, joint_entry hz,
        rationalAt, Matrix.of_apply] using h
    simpa only [ite_eq_right eq, joint_cast_sum, Int.cast_mul, joint_entry hz,
      Int.cast_zero, rationalAt, Matrix.of_apply] using h
  · intro i j
    have h := congrArg (fun t : ℤ => (t : ℚ)) (middle i j)
    simpa only [joint_cast_sum, Int.cast_mul, joint_entry hz, rationalAt, Matrix.of_apply] using h
  · intro x j
    have h := congrArg (fun t : ℤ => (t : ℚ)) (schur x j)
    simpa only [joint_cast_sum, Int.cast_mul, joint_entry hz, rationalAt, Matrix.of_apply] using h

end Butson.EightGap.Spin.Octic
