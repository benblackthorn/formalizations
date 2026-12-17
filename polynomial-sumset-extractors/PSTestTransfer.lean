module

public import PSCutData
import PSRare

/-! Correlation bounds for weak and strong programs from affine section tests. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem cut_score_le {N s : ℕ} (M : Option (Fin s × F) → Finset (V N))
    (partition : ∀ u : V N → ℝ, ∑ e, ∑ i ∈ M e, u i = ∑ i, u i)
    (score : V N → ℝ) (rate cost : ℝ) (hcost : 0 ≤ cost)
    (bound : ∀ e, (M e).Nonempty → |∑ i ∈ M e, score i| ≤ rate * (M e).card + cost) :
    |∑ i, score i| ≤ rate * 2 ^ N + 2 * ((s : ℝ) + 1) * cost := by
  have size : ∑ e, ((M e).card : ℝ) = 2 ^ N := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, cube_size, Nat.cast_pow, Nat.cast_two]
      using partition (fun _ => 1)
  have count : (Fintype.card (Option (Fin s × F)) : ℝ) ≤ 2 * ((s : ℝ) + 1) := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.cast_add,
      Nat.cast_mul, Nat.cast_two, Nat.cast_one, mul_comm (s : ℝ), mul_add, mul_one]
    exact add_le_add le_rfl one_le_two
  rw [← partition score]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ e, (rate * (M e).card + cost) := by
      refine Finset.sum_le_sum fun e _ => ?_
      rcases (M e).eq_empty_or_nonempty with h | h
      · simpa [h] using hcost
      · exact bound e h
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, size, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right count hcost)

/-- At pure rank `n - t`, the cost per cut index loses its auxiliary factor
when divided by the number of full inputs. -/
theorem test_transfer_of_cut : CutPartition → CutPartBound → TestTransfer := by
  intro cut part n t k b _ hk hkt mode f test m s P model
  have split : n - t + t = n := by omega
  obtain ⟨M, partition, valid⟩ :=
    cut n m s (n - t) (by omega) (Nat.sub_le _ _) mode P model
  let score := fun i => bitSign (f (mainBits n m i) + P.run i)
  have total := cut_score_le M partition score (1 / 2 ^ b) (2 ^ (k + t + m))
    (pow_nonneg zero_le_two _) fun e he =>
      part n m (n - t) t k b split mode f test (M e) P.run (valid e he)
  have pos : (0 : ℝ) < 2 ^ (n + m) := pow_pos zero_lt_two _
  rw [programCorrelation, uniformMean, abs_div, ← Finset.card_univ, cube_size, Nat.cast_pow,
    Nat.cast_two, abs_of_pos pos]
  refine (div_le_div_of_nonneg_right total pos.le).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ pos.ne', pow_add _ (k + t) m, pow_add _ n m,
    ← mul_assoc _ _ ((2 : ℝ) ^ m), mul_div_mul_right _ _ (pow_ne_zero _ two_ne_zero)]

/-- Failure of the weak program bound implies failure of the arbitrary section test. -/
theorem weak_program_lower_of_test : TestTransfer → WeakSections → WeakProgramLower := by
  intro transfer sections d hd
  obtain ⟨C, hC, bound⟩ := sections d hd
  refine ⟨C, hC, ?_⟩
  intro n t k b q hb ht hn hk hkt hq
  have hkpos : 1 ≤ k :=
    (Nat.mul_pos (Nat.mul_pos hC (Nat.two_pow_pos _)) ht).trans_le hk
  refine rare_of_imp (bound n t k b q hb ht hn hk hkt hq) ?_ le_rfl
  exact fun f fail test => fail (transfer n t k b ht hkpos hkt false (eval f) test)

private theorem program_bound_zero {n : ℕ} (t k : ℕ) (f : V n → F) :
    ProgramBound true t k 0 f := by
  intro m s P _
  rw [pow_zero, div_one]
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  have pos : (0 : ℝ) < Fintype.card (V (n + m)) := Nat.cast_pos.mpr Fintype.card_pos
  rw [programCorrelation, uniformMean, abs_div, abs_of_pos pos, div_le_iff₀ pos, one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [bitSign, apply_ite abs]

/-- One directional estimate controls all lower-degree perturbations and strong programs. -/
theorem strong_correlation_of_test :
    TestTransfer → DirectionTail → DirectionTest → StrongCorrelation := by
  intro transfer directions test d hd
  obtain ⟨C, hC, tail⟩ := directions d hd
  refine ⟨4 * C, Nat.mul_pos (by decide) hC, ?_⟩
  intro n t b q ht htn hn hb hq
  by_cases zero : b = 0
  · subst b
    simp [Rare, program_bound_zero]
  have scale : C ≤ 4 * C := by omega
  have bias : C * (2 * b + 1) ≤ t := by
    calc
      _ ≤ C * (4 * b) := Nat.mul_le_mul_left C (by omega)
      _ = 4 * C * b := by rw [← Nat.mul_assoc, Nat.mul_comm C]
      _ ≤ t := hb
  have room : 2 * t ≤ n := by omega
  have rare := tail n t (2 * b + 1) q ht room ((Nat.mul_le_mul_right n scale).trans hn)
    bias ((Nat.mul_le_mul_right q scale).trans hq)
  refine rare_of_imp rare ?_ le_rfl
  rintro f ⟨p, fail⟩ good
  exact fail (transfer n t (t + 2 * b) b ht (by omega) (by omega) true _
    (test d n t b ht room f good p))

end PolynomialSums
