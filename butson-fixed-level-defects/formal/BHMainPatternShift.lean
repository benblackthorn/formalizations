module

public import BHMainPatternInterval

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section

noncomputable section

namespace BHMain.Pattern
open scoped ComplexConjugate

/-- Unit complex exponential with angular frequency `a`. -/
@[expose] def tone (a t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ) * (a : ℂ))

theorem tone_ne (a t : ℝ) : tone a t ≠ 0 := by
  unfold tone
  apply Complex.exp_ne_zero

theorem shift (a t u : ℝ) : tone a (t+u) = tone a t * tone a u := by
  unfold tone
  rw [Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

theorem ordered_phase (z w : ℂ) (x y t : ℝ) :
    perturbed z x t * conj (perturbed w y t) = (z * conj w) * tone (x-y) t := by
  have diff : tone (x-y) t = tone x t * conj (tone y t) := by
    unfold tone
    rw [Complex.ofReal_sub, ← Complex.exp_conj, ← Complex.exp_add, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    congr 1
    ring
  rw [diff]
  change z * tone x t * conj (w * tone y t) = _
  rw [map_mul]
  ring

theorem distinguish {a b ε : ℝ} (ne : a ≠ b) (pos : 0 < ε) :
    ∃ u : ℝ, |u| < ε ∧ tone a u ≠ tone b u := by
  let q := Real.pi / (a-b)
  obtain ⟨n,hn⟩ := exists_nat_gt (|q| / ε)
  have np : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg q) pos.le) hn
  let u := q / (n : ℝ)
  have small : |u| < ε := by
    dsimp only [u]
    rw [abs_div, abs_of_pos np, div_lt_iff₀ np, mul_comm ε]
    exact (div_lt_iff₀ pos).mp hn
  have pi : (n : ℝ) * u * (a-b) = Real.pi := by
    dsimp only [u, q]
    field_simp [np.ne', sub_ne_zero.mpr ne]
  have flip : tone (a-b) u ^ n = -1 := by
    unfold tone
    rw [← Complex.exp_natCast_mul]
    have cast :
        (n : ℂ) * (Complex.I * (u : ℂ) * ((a-b : ℝ) : ℂ)) =
        (Real.pi : ℂ) * Complex.I := by
      calc
        _ = (((n : ℝ) * u * (a-b) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        _ = _ := by rw [pi]
    rw [cast, Complex.exp_pi_mul_I]
  have join : tone (a-b) u * tone b u = tone a u := by
    unfold tone
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  refine ⟨u, small, ?_⟩
  intro bad
  have e : tone (a-b) u = 1 := by
    apply mul_right_cancel₀ (tone_ne b u)
    rw [join, one_mul, bad]
  rw [e, one_pow] at flip
  norm_num at flip

end BHMain.Pattern
