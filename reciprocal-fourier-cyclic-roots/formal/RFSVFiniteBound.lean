module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.GroupWithZero.Invertible
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Polynomial Filter Topology

theorem family_continuous (P : Polynomial (Polynomial ℂ)) :
    Continuous (fun z : ℂ × ℂ => P.eval₂ (evalRingHom z.1) z.2) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [Polynomial.eval₂_add]
    exact hp.add hq
  | monomial n c =>
    simp only [Polynomial.eval₂_monomial]
    exact (c.continuous.comp continuous_fst).mul (continuous_snd.pow n)

/-- Monicity rules out escape to infinity, uniformly for every root
over nearby parameters. Only nonvanishing at (0,0) of the reverse is used. -/
theorem uniform_root_bound (P : Polynomial (Polynomial ℂ)) (hm : P.Monic) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℂ in 𝓝 0,
      ∀ y : ℂ, P.eval₂ (evalRingHom ε) y = 0 → ‖y‖ < C := by
  let U := {z : ℂ × ℂ | P.reverse.eval₂ (evalRingHom z.1) z.2 ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun (family_continuous P.reverse) continuous_const
  have h0 : ((0, 0) : ℂ × ℂ) ∈ U := by
    change P.reverse.eval₂ (evalRingHom 0) 0 ≠ 0
    rw [eval₂_eq_eval_map, ← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_reverse,
      hm.leadingCoeff, map_one]
    exact one_ne_zero
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h0)
  have hc := inv_pos.mpr (half_pos hδ)
  refine ⟨(δ / 2)⁻¹, hc, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with ε hε
  intro y hy
  by_contra hn
  have hl : (δ / 2)⁻¹ ≤ ‖y‖ := le_of_not_gt hn
  have hne : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc hl)
  have hu : ‖y⁻¹‖ < δ := by
    have h := inv_anti₀ hc hl
    rw [inv_inv] at h
    rw [norm_inv]
    exact lt_of_le_of_lt h (half_lt_self hδ)
  have hz : (ε, y⁻¹) ∈ U := by
    apply hs
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hε) (by simpa using hu)
  let : Invertible y := invertibleOfNonzero hne
  apply hz
  simpa only [invOf_eq_inv] using (eval₂_reverse_eq_zero_iff (evalRingHom ε) y P).mpr hy

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
