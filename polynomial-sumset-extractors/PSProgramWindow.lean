module

public import PolynomialSums
import PSRare

/-! Common size estimates and the error bound for both program models. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- Scaling the base by `L` pays for any factor at most `L` in positive degree. -/
theorem window_mul_pow {C L n T d : ℕ} (hd : 1 ≤ d) (hC : C ≤ L) (hn : n ≤ T ^ d) :
    C * n ≤ (L * T) ^ d := by
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul (hC.trans (Nat.le_self_pow (by omega) L)) hn

/-- Once the root reaches `A`, a linear cost fits in `A * T`, which in turn fits in `n`. -/
theorem window_scale {d n T A K B : ℕ} (hd : 2 ≤ d) (hT : 1 ≤ T)
    (hlarge : A ^ d ≤ n) (hlo : T ^ d ≤ n) (hhi : n < (T + 1) ^ d)
    (hA : 2 * K + B ≤ A) :
    A ≤ T ∧ A * T ≤ n ∧ K * (T + 1) + B ≤ A * T := by
  have hAT := Nat.le_of_lt_succ (lt_of_pow_lt_pow_left₀ d (Nat.zero_le _) (hlarge.trans_lt hhi))
  refine ⟨hAT, ?_, ?_⟩
  · calc
      A * T ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right T hAT
      _ ≤ T ^ d := Nat.pow_le_pow_right hT hd
      _ ≤ n := hlo
  · refine le_trans ?_ (Nat.mul_le_mul_right T hA)
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_succ]
    have hK := Nat.le_mul_of_pos_right K hT
    have hB := Nat.le_mul_of_pos_right B hT
    omega

private theorem mean_program_sign {n s : ℕ} (f : V n → F) (P : Program n s) :
    (uniformMean fun x => bitSign (f x + P.run x)) = 1 - 2 * programError f P := by
  have sign (a b : F) : bitSign (a + b) = 1 - 2 * (if b ≠ a then (1 : ℝ) else 0) := by
    have zero : ∀ u v : F, u + v = 0 ↔ v = u := by decide
    by_cases h : b = a <;> norm_num [bitSign, zero, h]
  simp only [uniformMean, sign, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.card_univ (α := V n), cube_size, Nat.cast_pow,
    Nat.cast_two, programError, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [sub_div, div_self (pow_ne_zero _ two_ne_zero), mul_div_assoc]

/-- Reserve one extra bit of bias for the size term. The correlation and error bounds
then hold for every allowed program, including all choices of auxiliary bits. -/
theorem program_window_bounds (budget : SmallBudget) {strong : Bool} {n t k b A T : ℕ}
    {f : V n → F} (bound : ProgramBound strong t k (b + 1) f)
    (hfit : k + t + (b + 1) + 1 ≤ A * T) :
    ∀ m s : ℕ, ∀ P : Program (n + m) s, (if strong then P.IsStrong else P.IsWeak) →
      (s + 1) * 2 ^ (A * T) ≤ 2 ^ n →
      programCorrelation f P ≤ 1 / (2 : ℝ) ^ b ∧
      (1 - 1 / (2 : ℝ) ^ b) / 2 ≤ programError (fun x => f (mainBits n m x)) P := by
  intro m s P model size
  have small := (Nat.mul_le_mul_left (s + 1) (Nat.pow_le_pow_right Nat.two_pos hfit)).trans size
  have corr : programCorrelation f P ≤ 1 / (2 : ℝ) ^ b := by
    refine ((bound m s P model).trans (budget n k t (b + 1) s small)).trans_eq ?_
    rw [pow_succ, div_mul_eq_div_div_swap, div_self two_ne_zero]
  refine ⟨corr, ?_⟩
  rw [programCorrelation, mean_program_sign (fun x => f (mainBits n m x)) P] at corr
  rw [div_le_iff₀ zero_lt_two, mul_comm, sub_le_comm]
  exact (le_abs_self _).trans corr

end PolynomialSums
