module

public import WalshRank

import WGateExamples
import WMultiProduct
import WMultiTest
import WSign
import WSolution

/-! # Concrete inputs for products and sums of binary labels -/

public section
noncomputable section
open Classical

namespace WalshRank.Examples

private theorem uniform_sum_bound : SumBound 2 (fun _ : Word 1 => 1 / 2) id 1 := by
  intro z
  let term (xy : Word 1 × Word 1) : ℝ := if xy.2 = z - xy.1 then 1 / 4 else 0
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Word 1)) _ term (fun x => by
    change (if (∑ i, x i) = z then ∏ _i : Fin 2, (1 / 2 : ℝ) else 0) =
      if x 1 = z - x 0 then 1 / 4 else 0
    norm_num [Fin.sum_univ_two, add_comm (x 0), ← eq_sub_iff_add_eq, Fin.prod_univ_two]),
    Fintype.sum_prod_type]
  norm_num [term, Fintype.sum_ite_eq', Finset.sum_const, card_word]

/-- Each side draws two independent uniform one-bit labels. With the Walsh predictor
and half weights on both sides, the weighted correlation is one quarter. -/
theorem sums_applied :
    let μ : (Word 1 → ℝ) := fun _ => 1 / 2
    let u : (Word 1 → ℝ) := fun _ => 1 / 2
    let v : (Word 1 → ℝ) := fun _ => 1 / 2
    let m := ∑ x, ∑ y, μ x * μ y * u x * v y * walsh x y * walsh x y
    m = 1 / 4 ∧ ∃ c : ℝ, 0 < c ∧
      |m| ^ (2 ^ 2 : ℕ) ≤ (2 : ℝ) ^ ((2 : ℝ)^2 - c / logSize 2 ^ 2) := by
  intro μ u v m
  have hμ : (∑ x, μ x) = 1 := by norm_num [μ, Finset.sum_const, card_word]
  obtain ⟨c, hc, bound⟩ := WalshRank.Verified.sums
  refine ⟨?_, c, hc, ?_⟩
  · calc
      m = ∑ _x : Word 1, ∑ _y : Word 1, (1 / 16 : ℝ) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rcases walsh_sign x y with h | h <;> norm_num [μ, u, v, h]
      _ = 1 / 4 := by norm_num [Finset.sum_const, card_word]
  · simpa only [id_eq, one_mul, mul_one, Nat.cast_one, Nat.cast_ofNat] using
      bound 1 2 2 (Word 1) (Word 1) μ μ id id 1 1 walsh u v
        le_rfl (by decide) ⟨1, rfl⟩ (by decide) (fun _ => by norm_num [μ]) hμ
        (fun _ => by norm_num [μ]) hμ zero_lt_one zero_lt_one
        uniform_sum_bound uniform_sum_bound walsh_sign
        (Gates.Examples.exact_prank walsh (by norm_num))
        (fun _ => by norm_num [u]) (fun _ => by norm_num [v])

/-- The product of the one-bit Walsh table and its repeated column at 1 satisfies
the joint rank bound at error one quarter. -/
theorem product_applied :
    PRank (fun x y : Word 1 => walsh x y * walsh x 1)
      ((2 * 2) ^ (66 * (2 * 2 + 2))) (1 / 4) := by
  let f (i : Fin 2) : Table 1 := fun x y => if i = 0 then walsh x y else walsh x 1
  have hf (i : Fin 2) : IsSign (f i) := by
    intro x y
    by_cases hi : i = 0
    · simpa only [f, ite_eq_left hi] using walsh_sign x y
    · simpa only [f, ite_eq_right hi] using walsh_sign x (1 : Word 1)
  have hprod (x y : Word 1) : (∏ i, f i x y) = walsh x y * walsh x 1 := by
    simp [Fin.prod_univ_two, f]
  simpa only [hprod, Fintype.card_fin, show ((2 : ℝ) ^ (2 : ℕ))⁻¹ = 1 / 4 by norm_num] using
    WalshRank.Verified.product 1 2 2 (Fin 2) f (by decide) hf
      (fun i => Gates.Examples.exact_prank (f i) (by norm_num))

/-- At error exponent zero, the empty product gives the constant-one table at rank one. -/
theorem empty_product_applied : PRank (fun _ _ : Word 1 => 1) 1 1 := by
  simpa only [Fintype.prod_empty, Fintype.card_fin, mul_zero, add_zero, pow_zero, inv_one] using
    Product.product_rank 1 1 0 (Fin 0) (fun i => Fin.elim0 i) le_rfl
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

/-- At relative density two the labels may be constant on one bit.
The two sides are still sampled independently. -/
theorem repeated_sums_applied :
    ∃ c : ℝ, 0 < c ∧ (1 : ℝ) ≤ 2 * 2 * (2 : ℝ) ^ ((2 : ℝ)^2 - c / logSize 1 ^ 2) := by
  let a : Unit → Word 1 := fun _ => 0
  let μ : Unit → ℝ := fun _ => 1
  have hs : SumBound 2 μ a 2 := by
    intro z
    simp only [μ, a, Finset.sum_const_zero, Finset.prod_const_one]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    split <;> norm_num
  have hr : PRankOn (fun _ _ : Unit => 1) 1 (1 / 3) := by
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, ?_⟩
    refine ⟨fun _ => zero_le_one, by simp, fun _ => by simp, ?_⟩
    rintro ⟨⟩ ⟨⟩
    norm_num
  obtain ⟨c, hc, h⟩ := Product.sum_test
  refine ⟨c, hc, ?_⟩
  have hm : ∑ x, μ x = 1 := by simp [μ]
  have bound := h 1 2 1 Unit Unit μ μ a a 2 2 (fun _ _ => 1) μ μ le_rfl (by decide)
    ⟨1, rfl⟩ le_rfl (fun _ => zero_le_one) hm (fun _ => zero_le_one) hm
    zero_lt_two zero_lt_two hs hs (fun _ _ => Or.inl rfl) hr
    (fun _ => by simp [μ]) (fun _ => by simp [μ])
  simpa [μ, a, walsh] using bound

end WalshRank.Examples
