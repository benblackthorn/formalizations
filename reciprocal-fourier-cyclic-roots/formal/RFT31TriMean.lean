module

public import RFT31TriCounts
public import RFT31TriDigit
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace

open RigidTrace

variable {ξ ω : ℂ} {w : Word}

theorem mean_bins (v : Phase → ℤ) (hξ : IsPrimitiveRoot ξ 9) :
    (∑ d : Phase, (v d : ℂ) * ξ ^ d.val) +
    (∑ d : Phase, (v d : ℂ) * (ξ ^ 4) ^ d.val) +
    (∑ d : Phase, (v d : ℂ) * (ξ ^ 7) ^ d.val) =
    (v 0 : ℂ) * 3 + (v 3 : ℂ) * (3 * ξ ^ 3) + (v 6 : ℂ) * (3 * ξ ^ 6) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ d : Phase, (v d : ℂ) *
        ((if d = 0 then (3 : ℂ) else 0) + (if d = 3 then 3 * ξ ^ 3 else 0) +
        (if d = 6 then 3 * ξ ^ 6 else 0)) := by
          refine Finset.sum_congr rfl ?_
          intro d _
          rw [← digit_sum hξ, mul_add, mul_add]
    _ = _ := by simp [mul_add, mul_ite, Finset.sum_add_distrib]

/-- The third-root trace, not the unaveraged half-period lag. -/
theorem lag_mean (hp : traceTest w) (hξ : IsPrimitiveRoot ξ 9) :
    autocorrelation w ξ 13 + autocorrelation w (ξ ^ 4) 13 +
    autocorrelation w (ξ ^ 7) 13 = -3 := by
  have as_bins (z : ℂ) : autocorrelation w z 13 =
      ∑ d : Phase, (jumpBin w d : ℂ) * z ^ d.val :=
    plain (difference w 13) z
  rw [as_bins, as_bins, as_bins, mean_bins _ hξ, hp.2, hp.1, Int.cast_add, Int.cast_one]
  calc
    _ = 3 * ((jumpBin w 0 : ℂ) + 1) * (1 + ξ ^ 3 + ξ ^ 6) - 3 := by ring
    _ = _ := by rw [third hξ]; ring

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.TripleTrace
