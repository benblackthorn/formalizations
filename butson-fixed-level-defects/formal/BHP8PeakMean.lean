module

public import BHP8PeakCubic
public import BHP8PeakWallis

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public section

/- Signed angle θ=2x−π. Uniform circle measure is dx/π, while the
   folded SO(3) angle law has the additional density 2s=1−cos θ. -/
noncomputable section
namespace BHP8.Peak
open scoped Real

/-- Squared cosine parameter for an angle running from zero to π. -/
def coord (x : ℝ) := 1 - Real.sin x ^ 2
/-- Uniform angular mean of a function of the squared cosine. -/
def avg (f : ℝ → ℝ) : ℝ := (∫ x in (0 : ℝ)..π, f (coord x)) / π
/-- Angular mean weighted by twice the squared cosine to model a rotation trace. -/
@[expose] def rot (f : ℝ → ℝ) : ℝ := avg fun s => 2*s*f s

theorem coord_mem (x : ℝ) : coord x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.sin_sq_le_one x), sub_le_self _ (sq_nonneg _)⟩

private theorem cc : Continuous coord := by unfold coord; fun_prop

theorem avg_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ g s) : avg f ≤ avg g := by
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  exact intervalIntegral.integral_mono_on Real.pi_pos.le
    ((show Continuous (fun x => f (coord x)) from hf.comp cc).intervalIntegrable _ _)
      ((show Continuous (fun x => g (coord x)) from hg.comp cc).intervalIntegrable _ _)
    (fun x _ => h _ (coord_mem x))

theorem avg_scale (c : ℝ) (f : ℝ → ℝ) :
    avg (fun s => c * f s) = c * avg f := by
  unfold avg
  rw [intervalIntegral.integral_const_mul]
  ring

theorem avg_const (c : ℝ) : avg (fun _ => c) = c := by
  unfold avg
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.pi_pos.ne']

theorem avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun s => f s + g s) = avg f + avg g := by
  unfold avg
  rw [intervalIntegral.integral_add
    ((show Continuous (fun x => f (coord x)) from hf.comp cc).intervalIntegrable _ _)
    ((show Continuous (fun x => g (coord x)) from hg.comp cc).intervalIntegrable _ _), add_div]

theorem avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun s => f s - g s) = avg f - avg g := by
  unfold avg
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun x => f (coord x)) from hf.comp cc).intervalIntegrable _ _)
    ((show Continuous (fun x => g (coord x)) from hg.comp cc).intervalIntegrable _ _), sub_div]

theorem avg_base (n : ℕ) : avg (fun s => base s ^ n) = evenWt n := by
  unfold avg
  simp only [base, coord, sub_sub_cancel, ← pow_mul]
  rw [integral_sin_pow_even]
  unfold evenWt
  field_simp [Real.pi_pos.ne']

theorem rot_base (n : ℕ) : rot (fun s => base s ^ n) = rotWt n := by
  have h (m : ℕ) : Continuous (fun s => base s ^ m) := by unfold base; fun_prop
  have e : (fun s => 2*s*base s ^ n) =
      fun s => 2*(base s ^ n - base s ^ (n+1)) := by
    funext s
    rw [pow_succ]
    unfold base
    ring
  unfold rot
  rw [e, avg_scale, avg_sub (h n) (h (n+1)), avg_base, avg_base, twice_diff]

theorem rot_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ g s) : rot f ≤ rot g :=
  avg_mono (f := fun s => 2*s*f s) (g := fun s => 2*s*g s)
    (by fun_prop) (by fun_prop) (fun s hs =>
    mul_le_mul_of_nonneg_left (h s hs) (mul_nonneg (by norm_num) hs.1))

theorem rot_scale (c : ℝ) (f : ℝ → ℝ) :
    rot (fun s => c * f s) = c * rot f := by
  unfold rot
  rw [← avg_scale]
  apply congrArg avg
  funext s
  ring

theorem rot_const (c : ℝ) : rot (fun _ => c) = c := by
  have e : rot (fun _ => 1) = 1 := by simpa [rotWt, evenWt] using rot_base 0
  simpa only [mul_one, e] using rot_scale c (fun _ => 1)

theorem continuous_inner {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (r : ℕ) : Continuous (fun s => rot (fun t => (a s + b t)^r)) := by
  have aux (k : ℕ) (g : ℝ → ℝ) (hg : Continuous g) :
      Continuous (fun s => avg (fun t => g t * (a s + b t)^k)) := by
    induction k generalizing g with
    | zero =>
      simp only [pow_zero, mul_one]
      exact continuous_const
    | succ k ih =>
      have e : (fun s => avg (fun t => g t * (a s+b t)^(k+1))) =
          fun s => a s * avg (fun t => g t * (a s+b t)^k) +
            avg (fun t => (g t*b t) * (a s+b t)^k) := by
        funext s
        rw [← avg_scale, ← avg_add (f := fun t => a s * (g t * (a s+b t)^k))
          (g := fun t => (g t*b t) * (a s+b t)^k) (by fun_prop) (by fun_prop)]
        apply congrArg avg
        funext t
        rw [pow_succ]
        ring
      rw [e]
      exact (ha.mul (ih g hg)).add (ih _ (hg.mul hb))
  exact aux r (fun t => 2*t) (by fun_prop)

end BHP8.Peak
end
