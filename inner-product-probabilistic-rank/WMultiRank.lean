module

public import WMultiBase

import WVote

/-! # Rank bound for the truncated product estimate -/

public section
noncomputable section
open Classical

namespace WalshRank.Product

/-- The sum of the inverse powers of two over the available levels is at most two. -/
theorem level_sum (R : ℕ) : (∑ j : Level R, ((2 : ℝ) ^ j.val)⁻¹) ≤ 2 := by
  induction R with
  | zero => norm_num
  | succ R ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, inv_one, Fin.val_succ, pow_succ, mul_inv_rev,
      ← Finset.mul_sum]
    linarith

private theorem bins_card_le (I : Type) [Fintype I] (R : ℕ) :
    (bins I R).card ≤ 2 ^ (R + Fintype.card I) := by
  let weight (j : I → Level R) : ℝ := ∏ i, ((2 : ℝ) ^ (j i).val)⁻¹
  have hweight (j : I → Level R) : 0 ≤ weight j :=
    Finset.prod_nonneg fun _ _ => by positivity
  -- Each allowed tuple contributes at least one after scaling the weights by `2 ^ R`.
  have hbin (j : I → Level R) (hj : j ∈ bins I R) : 1 ≤ (2 : ℝ) ^ R * weight j := by
    have hsum : (∑ i, (j i).val) ≤ R := (Finset.mem_filter.mp hj).2
    change 1 ≤ (2 : ℝ) ^ R * (∏ i, ((2 : ℝ) ^ (j i).val)⁻¹)
    rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
    rw [le_mul_inv_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by norm_num) hsum
  have hcard : ((bins I R).card : ℝ) ≤ (2 : ℝ) ^ (R + Fintype.card I) := by
    calc
      _ = ∑ _j ∈ bins I R, (1 : ℝ) := by simp
      _ ≤ ∑ j ∈ bins I R, (2 : ℝ) ^ R * weight j := Finset.sum_le_sum hbin
      _ ≤ ∑ j : I → Level R, (2 : ℝ) ^ R * weight j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
          mul_nonneg (by positivity) (hweight j)
      _ = (2 : ℝ) ^ R * (∏ _i : I, ∑ j : Level R, ((2 : ℝ) ^ j.val)⁻¹) := by
        rw [← Finset.mul_sum, Fintype.prod_sum (fun (_ : I) (j : Level R) =>
          ((2 : ℝ) ^ j.val)⁻¹)]
      _ ≤ (2 : ℝ) ^ R * (∏ _i : I, (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
            (fun _ _ => level_sum R)) (by positivity)
      _ = _ := by
        rw [pow_add]
        simp
  exact_mod_cast hcard

private theorem rank_delta_le {n r R : ℕ} (M : Level R → CM n) (hr : 1 ≤ r)
    (hM : ∀ j, (M j).rank ≤ (2 * r) ^ (64 * (j.val + 1))) (j : Level R) :
    (delta M j).rank ≤ (2 * r) ^ (65 * (j.val + 1)) := by
  have hb : 2 ≤ 2 * r := by omega
  calc
    (delta M j).rank ≤ 2 * (2 * r) ^ (64 * (j.val + 1)) := by
      unfold delta
      split
      · let prev : Level R := ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩
        change (M j - M prev).rank ≤ _
        have hneg : (-M prev).rank = (M prev).rank := by
          rw [← neg_one_smul ℂ (M prev)]
          exact Matrix.rank_smul_of_mem_nonZeroDivisors _
            (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
        have hprev : (M prev).rank ≤ (2 * r) ^ (64 * (j.val + 1)) := by
          refine (hM prev).trans (Nat.pow_le_pow_right (by omega) ?_)
          dsimp [prev]
          omega
        rw [sub_eq_add_neg]
        refine (rank_add_le _ _).trans ?_
        rw [hneg, two_mul]
        exact Nat.add_le_add (hM j) hprev
      · rw [sub_zero]
        have hj := hM j
        omega
    _ ≤ (2 * r) ^ (64 * (j.val + 1) + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hb
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

/-- The rank of the truncated product estimate with exponentially growing input ranks. -/
theorem rank_estimate {I : Type} [Fintype I] {n r R : ℕ}
    (M : I → Level R → CM n) (hr : 1 ≤ r)
    (hM : ∀ i j, (M i j).rank ≤ (2*r)^(64*(j.val+1))) :
    (estimate M).rank ≤ (2*r)^(66*(Fintype.card I+R)) := by
  let term (j : I → Level R) : CM n := Matrix.of fun x y => ∏ i, delta (M i) (j i) x y
  have hterm (j : I → Level R) (hj : j ∈ bins I R) :
      (term j).rank ≤ (2 * r) ^ (65 * (R + Fintype.card I)) := by
    have hsum : (∑ i, (j i).val) ≤ R := (Finset.mem_filter.mp hj).2
    calc
      _ ≤ ∏ i, (delta (M i) (j i)).rank := rank_entrywise_prod_le _ _
      _ ≤ ∏ i, (2 * r) ^ (65 * ((j i).val + 1)) :=
        Finset.prod_le_prod fun i _ => rank_delta_le (M i) hr (hM i) (j i)
      _ = (2 * r) ^ (65 * ((∑ i, (j i).val) + Fintype.card I)) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
        simp
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  change (∑ j ∈ bins I R, term j).rank ≤ _
  calc
    _ ≤ ∑ j ∈ bins I R, (term j).rank := rank_sum_le _ _
    _ ≤ ∑ _j ∈ bins I R, (2 * r) ^ (65 * (R + Fintype.card I)) := Finset.sum_le_sum hterm
    _ = (bins I R).card * (2 * r) ^ (65 * (R + Fintype.card I)) := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ 2 ^ (R + Fintype.card I) * (2 * r) ^ (65 * (R + Fintype.card I)) :=
      Nat.mul_le_mul_right _ (bins_card_le I R)
    _ ≤ (2 * r) ^ (R + Fintype.card I) * (2 * r) ^ (65 * (R + Fintype.card I)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by
      rw [← pow_add]
      congr 1
      omega

end WalshRank.Product
