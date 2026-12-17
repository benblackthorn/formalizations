module

public import PolynomialSums
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.BigOperators

/-! Exact joint distance for a bit with one input revealed. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n : ℕ}

private theorem centered_indicator (a : F) (z : V 1) (w : ℝ) :
    (if (fun _ : Fin 1 => a) = z then w else 0) - w / 2 =
      w * bitSign a * bitSign (z 0) / 2 := by
  have hit : (fun _ : Fin 1 => a) = z ↔ a = z 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => h.trans (congrArg z (Subsingleton.elim 0 i))⟩
  simp only [hit]
  rw [eq_div_iff two_ne_zero, sub_mul, div_mul_cancel₀ _ two_ne_zero]
  have binary : ∀ t : F, t = 0 ∨ t = 1 := by decide
  rcases binary a with rfl | rfl <;> rcases binary (z 0) with h | h <;>
    simp [h, bitSign, mul_two]

/-- Both possible outputs contribute half the absolute conditional bias times the row mass. -/
private theorem revealed_row (q : Law n) (h : V n → F) {w : ℝ} (hw : 0 ≤ w) :
    (∑ z : V 1, |(∑ y, if (fun _ => h y) = z then w * q.mass y else 0) - w / 2|) =
      w * |∑ y, q.mass y * bitSign (h y)| := by
  have center : (∑ y, w * q.mass y / 2) = w / 2 := by
    rw [← Finset.sum_div, ← Finset.mul_sum, q.total, mul_one]
  calc
    _ = ∑ _ : V 1, w * |∑ y, q.mass y * bitSign (h y)| / 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have hz : |bitSign (z 0)| = 1 := by simp [bitSign, apply_ite abs]
      rw [← center, ← Finset.sum_sub_distrib]
      simp only [centered_indicator, ← Finset.sum_div, ← Finset.sum_mul]
      simp only [mul_assoc, ← Finset.mul_sum, abs_div, abs_mul, abs_of_nonneg hw, hz,
        mul_one, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    _ = _ := by
      simp
      exact mul_div_cancel₀ _ two_ne_zero

/-- The sign of the conditional bias, with ties set to one, gives a unit weight
whose weighted bias equals twice the joint distance after revealing the first input. -/
theorem bias_revealed_of_signs (p q : Law n) (H : V n → V n → F) :
    let s (x : V n) : ℝ := if 0 ≤ ∑ y, q.mass y * bitSign (H x y) then 1 else -1
    (∀ x, ‖(s x : ℂ)‖ = 1) ∧
      2 * jointTV p q (fun x y (_ : Fin 1) => H x y) = weightedBias p q (fun x => s x) 1 H := by
  intro s
  have align (x : V n) :
      s x * (∑ y, q.mass y * bitSign (H x y)) = |∑ y, q.mass y * bitSign (H x y)| := by
    dsimp [s]
    split
    · rename_i h
      rw [one_mul, abs_of_nonneg h]
    · rename_i h
      rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  constructor
  · intro x
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp [s]
    split <;> simp
  have factor (x y : V n) :
      p.mass x * q.mass y * s x * bitSign (H x y) =
        p.mass x * (s x * (q.mass y * bitSign (H x y))) := by ac_rfl
  rw [jointTV, mul_div_cancel₀ _ two_ne_zero]
  simp only [pow_one, revealed_row q _ (p.nonneg _), weightedBias, Pi.one_apply, mul_one,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    factor, ← Finset.mul_sum, align]
  exact (abs_of_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (abs_nonneg _))).symm

/-- Choose the conditional signs on the side with larger joint distance. -/
theorem bias_revealed : BiasRevealed := by
  intro n p q H
  let out : V n → V n → V 1 := fun x y _ => H x y
  have unit (x : V n) : ‖(1 : V n → ℂ) x‖ ≤ 1 := (Complex.norm_of_nonneg zero_le_one).le
  rcases le_total (jointTV p q out) (jointTV q p (fun y x => out x y)) with h | h
  · obtain ⟨hv, heq⟩ := bias_revealed_of_signs q p (fun y x => H x y)
    refine ⟨1, _, unit, fun y => (hv y).le, ?_⟩
    dsimp only
    rw [max_eq_right h, heq]
    apply le_of_eq
    unfold weightedBias
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    ac_rfl
  · obtain ⟨hu, heq⟩ := bias_revealed_of_signs p q H
    refine ⟨_, 1, fun x => (hu x).le, unit, ?_⟩
    dsimp only
    rw [max_eq_left h, heq]

end PolynomialSums
