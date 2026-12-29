module

public import RFT31MinorDelete

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open Matrix

variable {m : ℕ} {ι : Type} {R : ι → Fin m → ℤ}

theorem zero_total_det (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ)
    (h : ∀ i, (∑ j, A i j) = 0) : A.det = 0 := by
  have hz : A *ᵥ (fun _ => (1 : ℤ)) = 0 := by
    funext i
    change (∑ j, A i j * 1) = 0
    simpa only [mul_one] using h i
  exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hz
    (i := 0) (one_mem _)

theorem directed_bound (A : Matrix (Fin m) (Fin m) ℤ)
    (hd : ∀ i, directed (A i)) : |A.det| ≤ 1 := by
  induction m with
  | zero => simp [Matrix.det_fin_zero]
  | succ m ih =>
    by_cases hall : ∀ i, (∑ j, A i j) = 0
    · rw [zero_total_det A hall, abs_zero]
      exact zero_le_one
    obtain ⟨i, hi⟩ := not_forall.mp hall
    obtain ⟨j, hj, hz⟩ := (row_choice (hd i)).resolve_left hi
    have hb := ih (A.submatrix i.succAbove j.succAbove) (delete_preserves A hd i j)
    rw [Matrix.det_succ_row A i, Finset.sum_eq_single j]
    · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact (mul_le_mul_of_nonneg_right hj (abs_nonneg _)).trans
        (by rw [one_mul]; exact hb)
    · intro k _ hk
      rw [hz k hk, mul_zero, zero_mul]
    · simp

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
