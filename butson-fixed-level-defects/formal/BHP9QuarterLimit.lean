module

public import BHP9QuarterTails
public import BHP8PeakAngles
public import BHP8PeakLimits

import BHP8CircleAverage
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public section

/- Only the scalar circle integration law is reused. No H8 operator or
   H8 rate enters the argument. All three tails are controlled separately. -/
noncomputable section
namespace BHP9.Packing.Quarter
open Filter MeasureTheory
open scoped Topology ComplexConjugate
open BHP8.Peak (cap alpha)
open Butson.EightMoment.PeakBridge (circleCoord circleKernel circleValue)
open Butson.EightMoment.PeakBridge.Round (one_used)

variable {G J : Type} [Group G] [Fintype J] [DecidableEq J]
  {A : G →* Matrix J J ℂ} {g : G}

theorem wheel_trace (s : Orbit A g) (hs : Sizes s) (z : Circle) :
    (s.wheel z).trace / 36 = (cap (circleCoord z) : ℂ) := by
  have e : (z : ℂ) + conj (z : ℂ) = 2 * (((z : ℂ).re) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring
  rw [Orbit.wheel,Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,
    Matrix.trace_smul,smul_eq_mul,smul_eq_mul,hs.fixed,hs.pos,hs.neg]
  unfold cap circleCoord
  push_cast
  calc
    _ = (30 + 3 * ((z : ℂ) + conj (z : ℂ))) / 36 := by ring
    _ = _ := by rw [e]; ring

variable {mCircle : MeasurableSpace Circle} [OpensMeasurableSpace Circle] [MeasurableMul Circle]
  (ν : Measure Circle) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

theorem main_term (U : Matrix J J ℂ) (s : Orbit A g) (hs : Sizes s) (r : ℕ) :
    residue ν U s r 0 = (BHP8.Peak.first r : ℂ) := by
  have e : (∫ z, cap (circleCoord z)^r ∂ν) = BHP8.Peak.first r := by
    simpa only [circleValue,circleKernel,ite_true,BHP8.Peak.first] using one_used ν 0 r
  unfold residue
  simp only [pow_zero,one_mul,wheel_trace s hs,← Complex.ofReal_pow]
  rw [integral_complex_ofReal,e]

private theorem to_real (d r : ℕ) (x : ℝ) (b c e : ℂ)
    (p : (d : ℂ) / 36^r = ((x : ℂ) + b + c + e) / 4) :
    (d : ℝ) / 36^r = (x + b.re + c.re + e.re) / 4 := by
  have t : (((d : ℝ) / 36^r : ℝ) : ℂ) * 4 = (x : ℂ) + b + c + e := by
    push_cast
    exact (eq_div_iff (by norm_num : (4 : ℂ) ≠ 0)).mp p
  apply (eq_div_iff (by norm_num : (4 : ℝ) ≠ 0)).mpr
  have h := congrArg Complex.re t
  have four (y : ℝ) : ((y : ℂ) * 4).re = y * 4 := by
    rw [← Complex.ofReal_ofNat,← Complex.ofReal_mul,Complex.ofReal_re]
  simpa only [four,Complex.add_re,Complex.ofReal_re] using h

variable [TopologicalSpace G] [CompactSpace G] [Nonempty J]

theorem leading (ca : ∀ i j, Continuous fun x => A x i j)
    (unit : ∀ x, A x ∈ unitary (Matrix J J ℂ))
    (fixed : ∃ v : J → ℂ, v ≠ 0 ∧ ∀ x, (A x).mulVec v = v)
    (faithful : Function.Injective A) (card : Fintype.card J = 36)
    (u : G) (s : Orbit A (u^4)) (hs : Sizes s) (C : Minus (A u))
    (E : ℕ → ℕ) (read : ∀ r, (E r : ℂ) / 36^r =
      (residue ν (A u) s r 0 + residue ν (A u) s r 1 +
        residue ν (A u) s r 2 + residue ν (A u) s r 3) / 4) :
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((E r : ℝ) / 36^r))
      atTop (𝓝 (alpha/4)) := by
  have tail (k : ℕ) (hk : Tail k) := decays ν (A u) s k
    (off_peak ca unit fixed faithful card u s hs C k hk)
  have t := ((BHP8.Peak.circle.add (tail 1 (Or.inl rfl))).add
    (tail 2 (Or.inr (Or.inl rfl)))).add (tail 3 (Or.inr (Or.inr rfl)))
  simp only [add_zero] at t
  refine (t.div (tendsto_const_nhds (x := (4 : ℝ))) (by norm_num)).congr'
    (Eventually.of_forall ?_)
  intro r
  have e := read r
  rw [main_term ν _ s hs] at e
  simp only [Pi.div_apply, to_real _ _ _ _ _ _ e]
  ring

end BHP9.Packing.Quarter
end
