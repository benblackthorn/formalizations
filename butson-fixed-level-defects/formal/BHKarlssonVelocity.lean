module

public import BHKarlssonStatement

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star

public section

noncomputable section

namespace BHKarlsson

open Filter
open BHPrintedPair.P8 (base)
open scoped Topology ComplexConjugate

variable {c : Bool} {F : Point → Seed}

theorem along (v : Point) : AnalyticAt ℝ (fun t : ℝ => t • v) 0 := by
  apply AnalyticAt.pi
  intro i
  exact (analyticAt_id (𝕜 := ℝ)).mul (analyticAt_const (v := v i))

theorem along_marked (hm : ∀ᶠ t in 𝓝 0, Marked c (F t)) (v : Point) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Marked c (F (s • v)) := by
  have t : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (along v).continuousAt.tendsto
  exact t.eventually hm

theorem deriv_zero {f : ℝ → ℂ} {z w : ℂ} (d : HasDerivAt f z 0)
    (e : ∀ᶠ s in 𝓝 (0 : ℝ), f s = w) : z = 0 :=
  d.unique ((hasDerivAt_const 0 w).congr_of_eventuallyEq e)

private theorem imaginary {w z : ℂ} (unit : z * conj z = 1)
    (d : w * conj z + z * conj w = 0) :
    w = Complex.I * z * ((w * conj z).im : ℂ) := by
  have e : (w * conj z).re = 0 := by
    have h := congrArg Complex.re d
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.zero_re] at h ⊢
    linarith
  have t := Complex.re_add_im (w * conj z)
  rw [e, Complex.ofReal_zero, zero_add] at t
  calc
    w = z * (w * conj z) := by rw [mul_left_comm, unit, mul_one]
    _ = _ := by rw [← t]; simp; ring

/-- The real-linear differential after removing the base phases. -/
def angular (f : Point → Seed) :
    Point →ₗ[ℝ] Matrix (Fin 6) (Fin 6) ℝ where
  toFun v := Matrix.of fun i j => (fderiv ℝ f 0 v i j * conj (base i j)).im
  map_add' v w := by
    ext i j
    simp [add_mul]
  map_smul' a v := by
    ext i j
    simp
    ring

private theorem derivative (ha : AnalyticAt ℝ F 0) (v : Point) :
    HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F 0 v) 0 := by
  have d : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 d (zero_smul ℝ v).symm

theorem angular_velocity (h0 : F 0 = base) (ha : AnalyticAt ℝ F 0)
    (hm : ∀ᶠ t in 𝓝 0, Marked c (F t)) (v : Point) : Velocity F v (angular F v) := by
  intro i j
  have d := hasDerivAt_pi.mp (hasDerivAt_pi.mp (derivative ha v) i) j
  have h := deriv_zero (d.mul d.star) ((along_marked hm v).mono fun _ m => m.1.1 i j)
  have unit := hm.self_of_nhds.1.1 i j
  simp only [zero_smul, h0, Complex.star_def] at h unit
  exact d.congr_deriv (imaginary unit h)

theorem angular_injective (h0 : F 0 = base) (ha : AnalyticAt ℝ F 0)
    (hm : ∀ᶠ t in 𝓝 0, Marked c (F t)) (inj : Function.Injective (fderiv ℝ F 0)) :
    Function.Injective (angular F) := by
  intro v w e
  apply inj
  funext i j
  have eq (u : Point) : fderiv ℝ F 0 u i j =
      Complex.I * base i j * (angular F u i j : ℂ) :=
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp (derivative ha u) i) j).unique
      (angular_velocity h0 ha hm u i j)
  rw [eq v, eq w, e]

end BHKarlsson
end
