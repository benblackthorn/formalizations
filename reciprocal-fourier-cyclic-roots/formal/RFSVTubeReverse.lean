module

public import RFSVTubeJoint
public import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.GroupWithZero.Invertible

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

open Polynomial Filter Topology

variable {σ : Type*}

theorem reverse_nonzero (P : Polynomial (MvPolynomial σ ℂ)) (hP : P.Monic)
    (a : σ → ℂ) (h : ∀ y, P.eval₂ (MvPolynomial.eval a) y = 0 → y = 0) (u : ℂ) :
    P.reverse.eval₂ (MvPolynomial.eval a) u ≠ 0 := by
  by_cases hu : u = 0
  · subst u
    rw [eval₂_eq_eval_map, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_reverse,
      hP.leadingCoeff, map_one]
    exact one_ne_zero
  · let : Invertible (u⁻¹) := invertibleOfNonzero (inv_ne_zero hu)
    intro he
    apply inv_ne_zero hu
    apply h
    apply (eval₂_reverse_eq_zero_iff (MvPolynomial.eval a) u⁻¹ P).mp
    simpa only [invOf_eq_inv, inv_inv] using he

/-- If all roots above a are zero, then *every* nearby root is small.
Using the reciprocal chart retains the point at infinity as a test too. -/
theorem all_roots_small (P : Polynomial (MvPolynomial σ ℂ)) (hP : P.Monic)
    (a : σ → ℂ) (h : ∀ y, P.eval₂ (MvPolynomial.eval a) y = 0 → y = 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 a, ∀ y, P.eval₂ (MvPolynomial.eval z) y = 0 → ‖y‖ < δ := by
  have hc := isCompact_closedBall (0 : ℂ) δ⁻¹
  have ht := eventually_avoids P.reverse a _ hc (fun u _ => reverse_nonzero P hP a h u)
  filter_upwards [ht] with z hz
  intro y hy
  by_contra hn
  have hlarge : δ ≤ ‖y‖ := le_of_not_gt hn
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hδ hlarge)
  have hmem : y⁻¹ ∈ Metric.closedBall (0 : ℂ) δ⁻¹ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
    exact inv_anti₀ hδ hlarge
  let : Invertible y := invertibleOfNonzero hy0
  apply hz _ hmem
  simpa only [invOf_eq_inv] using (eval₂_reverse_eq_zero_iff (MvPolynomial.eval z) y P).mpr hy

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
