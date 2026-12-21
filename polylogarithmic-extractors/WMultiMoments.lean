module

public import WMultiBase

/-! # The exponential moment of the last failure controls the sum of levels -/

public section
noncomputable section
open Classical

namespace WalshRank.Product

private theorem pow_lastFailure_le {R : ℕ} (bad : Level R → Prop) :
    (2 : ℝ) ^ lastFailure bad ≤
      1 + ∑ j : Level R, if bad j then (2 : ℝ) ^ (j.val + 1) else 0 := by
  have hnonneg (j : Level R) : 0 ≤ (if bad j then (2 : ℝ) ^ (j.val + 1) else 0) := by
    split_ifs <;> positivity
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun j : Level R => if bad j then j.val + 1 else 0)
  unfold lastFailure
  rw [hmax]
  by_cases hb : bad j
  · rw [ite_eq_left hb]
    have hle := Finset.single_le_sum (fun i _ => hnonneg i) hj
    rw [ite_eq_left hb] at hle
    exact hle.trans (le_add_of_nonneg_left zero_le_one)
  · rw [ite_eq_right hb, pow_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnonneg i)

/-- The exponential moment is at most one plus the sum over levels `j` of
`2 ^ (j + 1)` times the probability of failure at that level. -/
theorem failure_moment {R : ℕ} {Ω : Type} [Fintype Ω] (p : Ω → ℝ)
    (hp : ∀ w, 0 ≤ p w) (h1 : (∑ w, p w) = 1) (bad : Ω → Level R → Prop)
    (he : ∀ j, (∑ w, if bad w j then p w else 0) ≤ ((2 : ℝ) ^ (2 * (j.val + 1)))⁻¹)
    (hgeom : (∑ j : Level R, ((2 : ℝ) ^ j.val)⁻¹) ≤ 2) :
    (∑ w, p w * (2 : ℝ) ^ lastFailure (bad w)) ≤ 2 := by
  calc
    (∑ w, p w * (2 : ℝ) ^ lastFailure (bad w)) ≤
        ∑ w, p w * (1 + ∑ j : Level R, if bad w j then (2 : ℝ) ^ (j.val + 1) else 0) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (pow_lastFailure_le (bad w)) (hp w)
    _ = 1 + ∑ j : Level R, (2 : ℝ) ^ (j.val + 1) * (∑ w, if bad w j then p w else 0) := by
      simp_rw [mul_add, mul_one, Finset.mul_sum]
      rw [Finset.sum_add_distrib, h1, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hb : bad w j <;> simp [hb, mul_comm]
    _ ≤ 1 + ∑ j : Level R, (2 : ℝ)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ := by
      apply add_le_add_right
      refine Finset.sum_le_sum fun j _ => ?_
      calc
        _ ≤ (2 : ℝ) ^ (j.val + 1) * ((2 : ℝ) ^ (2 * (j.val + 1)))⁻¹ :=
          mul_le_mul_of_nonneg_left (he j) (by positivity)
        _ = (2 : ℝ)⁻¹ * ((2 : ℝ) ^ j.val)⁻¹ := by
          rw [two_mul, pow_add (2 : ℝ) (j.val + 1), mul_inv_rev,
            mul_inv_cancel_left₀ (by positivity : (2 : ℝ) ^ (j.val + 1) ≠ 0),
            pow_succ, mul_inv_rev]
    _ = 1 + (2 : ℝ)⁻¹ * ∑ j : Level R, ((2 : ℝ) ^ j.val)⁻¹ := by
      rw [Finset.mul_sum]
    _ ≤ 1 + (2 : ℝ)⁻¹ * 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hgeom (by positivity)) 1
    _ = 2 := by norm_num

/-- A product of block weights obeys the exponential Markov bound for the total budget. -/
theorem over_budget {I : Type} [Fintype I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Ω i → ℝ) (hp : ∀ i w, 0 ≤ p i w) (J : ∀ i, Ω i → ℕ)
    (h : ∀ i, (∑ w, p i w * (2 : ℝ) ^ (J i w)) ≤ 2) (k : ℕ) :
    (∑ w : (∀ i, Ω i),
      if Fintype.card I + k < ∑ i, J i (w i) then ∏ i, p i (w i) else 0) ≤
        ((2 : ℝ) ^ k)⁻¹ := by
  let mass (w : ∀ i, Ω i) : ℝ := ∏ i, p i (w i)
  let t := Fintype.card I + k
  have hmass (w : ∀ i, Ω i) : 0 ≤ mass w := Finset.prod_nonneg fun i _ => hp i (w i)
  have hmoment : (∑ w : (∀ i, Ω i), mass w * (2 : ℝ) ^ (∑ i, J i (w i))) ≤
      (2 : ℝ) ^ Fintype.card I := by
    calc
      _ = ∏ i, ∑ w, p i w * (2 : ℝ) ^ (J i w) := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ _i : I, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ =>
          Finset.sum_nonneg fun w _ => mul_nonneg (hp i w) (by positivity)) (fun i _ => h i)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  have hthreshold : 0 < (2 : ℝ) ^ t := by positivity
  change (∑ w : (∀ i, Ω i), if t < ∑ i, J i (w i) then mass w else 0) ≤ _
  calc
    _ ≤ (∑ w : (∀ i, Ω i), mass w * (2 : ℝ) ^ (∑ i, J i (w i))) / (2 : ℝ) ^ t := by
      apply (le_div_iff₀ hthreshold).2
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ => ?_
      split_ifs with hw
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hw.le) (hmass w)
      · rw [zero_mul]
        exact mul_nonneg (hmass w) (by positivity)
    _ ≤ (2 : ℝ) ^ Fintype.card I / (2 : ℝ) ^ t :=
      (div_le_div_iff_of_pos_right hthreshold).2 hmoment
    _ = _ := by
      dsimp only [t]
      rw [pow_add, div_mul_cancel_left₀ (by positivity)]

end WalshRank.Product
