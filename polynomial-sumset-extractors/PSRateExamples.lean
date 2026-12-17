module

public import PolynomialSums
import PSCubicProofsFeatures
import PSFurtherResults
import PSRateNumerics
import PSUniformGradient

/-! Grid extraction, sampling, rank corrections and a cubic gradient count. -/

public section
noncomputable section
namespace PolynomialSums.Examples

private theorem quartic_dimensions {C : ℕ} (hC : 0 < C) :
    ∃ s k : ℕ, 128 ≤ s ∧ 1 ≤ k ∧ 2 * k = s ^ 2 ∧ k / (C * 4) = 16 * s := by
  let s := 128 * C
  let k := C * 4 * (16 * s)
  have hk : 0 < k := by unfold k s; positivity
  refine ⟨s, k, by omega, hk, ?_, Nat.mul_div_cancel_left _ (by positivity)⟩
  unfold k s
  ring

/-- In dimension `s² = 2k`, both rank scales give multiplier `s`. With the equality mask,
the bias and agreement tests hold at bias one quarter for every rank through `s³`,
except with probability at most `2^(-4096 s⁴)`. -/
theorem grid_rate_applied :
    ∃ s k : ℕ, 128 ≤ s ∧ 2 * k = s ^ 2 ∧
      let g (x y : V (2 * k)) : F := if x = y then 1 else 0
      g 0 0 = 1 ∧ g 0 1 = 0 ∧
      Rare (fun f : Coeff (2 * k) 4 => ¬ ∀ r : ℕ, r ≤ s ^ 3 → RobustSumTest k 2 r g f)
        (4096 * s ^ 4) := by
  obtain ⟨C, hC, rate⟩ := grid_rate
  obtain ⟨s, k, hs, hk, hn, hw⟩ := quartic_dimensions hC
  refine ⟨s, k, hs, hn, ?_⟩
  intro g
  have hne : (0 : V (2 * k)) ≠ 1 := fun h => zero_ne_one (congrFun h ⟨0, by omega⟩)
  refine ⟨ite_eq_left rfl, ite_eq_right hne, ?_⟩
  have cube : (k / (C * 4)) ^ (4 - 1) = 2 ^ (6 * 2) * (2 * k) * s := by
    rw [hw, hn]
    ring
  have size : 2 ^ (6 * 2) * (2 * k) ≤ (k / (C * 4)) ^ (4 - 1) := by
    rw [cube]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have rare := (rate 4 4 (2 * k) k 2 le_rfl le_rfl hk (by omega) (by decide) size).2.2 g
  have short : (k / (C * 4)) ^ ((4 - 2) / 2) / 2 ^ (2 * 2) = s := by
    rw [hw, show (4 - 2) / 2 = 1 by decide, pow_one]
    exact Nat.mul_div_cancel_left _ (by decide)
  have failure : (k / (C * 4)) ^ 4 / 2 ^ (2 * 2) = 4096 * s ^ 4 := by
    rw [hw, show (16 * s) ^ 4 = 16 * (4096 * s ^ 4) by ring]
    exact Nat.mul_div_cancel_left _ (by decide)
  have rank : 2 * s * k = s ^ 3 := by rw [Nat.mul_right_comm, hn, pow_succ s 2]
  rw [cube, Nat.mul_div_cancel_left _ (by positivity), short, min_self, rank, failure] at rare
  exact rare

/-- In dimension 24 at rank seven and bias one quarter, a grid record for lists
of length `2^17` costs at most `2^24` bits. -/
theorem grid_price_applied :
    let T := 2 ^ 17
    2 * 24 * T + 2 * 7 * T + 2 * T + 24 ^ 2 ≤ 2 ^ 24 := by
  exact Nat.le_of_mul_le_mul_left (grid_price 24 7 2 (2 ^ 17) (by decide)) (by decide)

/-- Exactly 32 polynomials of degree at most three on three bits have gradient
`(0,1,1)` at `(1,0,1)`. -/
theorem gradient_uniform_applied :
    Nat.card {f : Coeff 3 3 // grad f ![1, 0, 1] = ![0, 1, 1]} = 32 := by
  have count := gradient_uniform 3 3 (by decide) ![1, 0, 1] ![0, 1, 1]
  have all : ∀ S : Finset (Fin 3), S.card ≤ 3 := fun S =>
    (Finset.card_le_univ S).trans_eq (Fintype.card_fin 3)
  rw [Fintype.card_fun, ZMod.card, Fintype.card_congr (Equiv.subtypeUnivEquiv all),
    Fintype.card_finset, Fintype.card_fin] at count
  exact Nat.mul_right_cancel (by decide : 0 < 2 ^ 3) count

/-- Move mass `1/16` between the two atoms. The change in the mean of the
sign test is exactly `1/8` and the initial mean is `1/2`. -/
theorem grid_transfer_applied :
    ∃ i : Fin 2, (1 : ℝ) / 8 < ∑ x : Fin 2, (if x = i then 1 else 0) * ![(1 : ℝ), -1] x := by
  let p : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let w : Fin 2 → ℝ := ![11 / 16, 5 / 16]
  let q : Fin 2 → Fin 2 → ℝ := fun i x => if x = i then 1 else 0
  let s : Fin 2 → ℝ := ![1, -1]
  have hw : ∀ i, 0 ≤ w i := by intro i; fin_cases i <;> norm_num [w]
  have hs : ∀ x, |s x| ≤ 1 := by intro x; fin_cases x <;> norm_num [s]
  have h := grid_transfer 2 2 p q w s (1 / 8) hw (by norm_num [Fin.sum_univ_two, w]) hs
    (by norm_num [Fin.sum_univ_two, p, w, q])
  exact h.2 (by norm_num [Fin.sum_univ_two, s, p])

/-- The two diagonal products on two bits use distinct coordinates. -/
theorem bilinear_rank_applied :
    TableRankAtMost 3 (fun x y : V 2 => x 0 * y 0 + x 1 * y 1) := by
  let P : V 2 →ₗ[F] F := LinearMap.proj 1
  have h : TableRankAtMost 1 (fun x y : V 2 => x 0 * y 0) := by
    refine ⟨fun x _ => x 0, fun y _ => y 0, fun x y => ?_⟩
    simp [dotProduct]
  exact bilinear_rank 2 1 _ (P.smulRight P) h

end PolynomialSums.Examples
