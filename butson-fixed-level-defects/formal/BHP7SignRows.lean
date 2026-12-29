module

public import BHP7Corners

public section

/-! Factor six rather than 36. The diagonal corner is exactly one,
so the rational diagonal multipliers are −5 (plus) and 7 (minus). -/

noncomputable section
open Butson.SheetMeasure
namespace Butson.EightGap.Spin

variable {H : Seed}

theorem residual (g : Physical.Balanced H) (b : Bool) (p : Cell) (x : Cell → ℂ) :
    (∑ q, corner H p q * (weight ℂ b p q * x q)) =
    6 * ((rectangle H).mulVec x p - sign ℂ b * x p) := by
  calc
    _ = ∑ q, ((6 : ℂ) * (rectangle H p q * x q) -
        if q = p then 6 * (sign ℂ b * x p) else 0) := by
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [← mul_assoc (6 : ℂ) (rectangle H p q) (x q), ← corner_scale]
      by_cases h : q = p
      · subst q
        simp only [corner_diag g, weight, ite_true]
        ring
      · simp only [weight, ite_eq_right h, one_mul, sub_zero]
    _ = _ := by
      have hit : (∑ q : Cell, if q = p then (6 : ℂ) * (sign ℂ b * x p) else 0) =
          6 * (sign ℂ b * x p) := by
        rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
        · rw [ite_eq_left rfl]
        · intro q _ ne
          rw [ite_eq_right ne]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hit, mul_sub]; rfl

theorem sign_rows (g : Physical.Balanced H) (b : Bool) (x : Cell → ℂ) :
    (rectangle H).mulVec x = sign ℂ b • x ↔
    ∀ p, (∑ q, corner H p q * (weight ℂ b p q * x q)) = 0 := by
  rw [funext_iff]
  refine forall_congr' (fun p => ?_)
  rw [residual g, mul_eq_zero, or_iff_right (by norm_num : (6 : ℂ) ≠ 0), sub_eq_zero]
  rfl

end Butson.EightGap.Spin
end
