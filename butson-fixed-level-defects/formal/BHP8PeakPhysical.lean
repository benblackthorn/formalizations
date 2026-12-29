module

public import BHP8PeakClock
public import BHP8SixMoment
public import BHP8ClockFields
public import BHP3OrderedDefects

public section

/- The two physical orders are 6^r and 6^r*q respectively. One external
   Fourier axis is not inside the tensor power. Both anchor axes use zero. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open Filter
open scoped Real Topology
open BHP3Rect.Numbered (rows defects)
open Butson.TensorScale.Literal.Bridge (holding)
open BHP8.Peak (Leading Share cut realIntegral jointIntegral weight)

/-- Full real tangent dimension of the uninflated order-six seed power. -/
@[expose] def bareE (r : ℕ) := Module.finrank ℝ (rows Complex.ofRealHom (bare r))
/-- Full rational tangent dimension of the uninflated seed power. -/
@[expose] def bareJ (r : ℕ) := Module.finrank ℚ (rows (Rat.castHom ℂ) (bare r))
/-- Real and rational defects after dephasing at the all-zero word. -/
def bareA (r : ℕ) := defects (bare r) (fun _ => 0)

theorem bare_strip (r : ℕ) :
    bareE r = cut 1 r + (bareA r).1 ∧ bareJ r = cut 1 r + (bareA r).2 := by
  rw [cut, one_mul]
  exact ⟨(bare_fields r).1.trans (bare_first r).1,
    (bare_fields r).2.trans (bare_first r).2⟩

theorem from_bare
    (cyclic : ∀ r : ℕ, (Module.finrank ℂ (holding B {1} r) : ℝ) / 36^r =
      realIntegral (fun _ => 1) r)
    (joint : ∀ r : ℕ, (Module.finrank ℂ (holding B Set.univ r) : ℝ) / 36^r =
      jointIntegral (fun _ => 1) r) :
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((bareE r : ℝ) / 36^r))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
    Tendsto (fun r : ℕ => (r : ℝ)^3 * ((bareJ r : ℝ) / 36^r))
      atTop (𝓝 (27 / (4 * π))) ∧
    Leading 1 (fun r => (bareA r).1) (fun r => (bareA r).2) ∧
    Share bareE bareJ ∧ Share (fun r => (bareA r).1) (fun r => (bareA r).2) := by
  apply BHP8.Peak.bare
  refine ⟨?_, ?_, fun r => (bare_strip r).1, fun r => (bare_strip r).2⟩
  · intro r
    rw [bareE, (bare_fields r).1]
    exact cyclic r
  · intro r
    rw [bareJ, (bare_fields r).2]
    exact joint r

/-- Full real tangent dimension with one external Fourier factor. -/
@[expose] def clockE (q : ℕ) [NeZero q] (r : ℕ) :=
  Module.finrank ℝ (rows Complex.ofRealHom (clock q r))

/-- Full rational tangent dimension with one external Fourier factor. -/
@[expose] def clockJ (q : ℕ) [NeZero q] (r : ℕ) :=
  Module.finrank ℚ (rows (Rat.castHom ℂ) (clock q r))

/-- Dephased defect pair with zero as both the seed word and the Fourier coordinate. -/
def clockA (q : ℕ) [NeZero q] (r : ℕ) := defects (clock q r) (origin q r)

variable {q : ℕ} [NeZero q]

theorem clock_strip (h : 8 ∣ q) (r : ℕ) :
    clockE q r = cut q r + (clockA q r).1 ∧ clockJ q r = cut q r + (clockA q r).2 := by
  rw [cut, Nat.mul_comm q (6^r)]
  exact ⟨(clock_fields h r).1.trans (clock_first h r).1,
    (clock_fields h r).2.trans (clock_first h r).2⟩

theorem from_external (h : 8 ∣ q)
    (cyclic : ∀ r : ℕ, (Module.finrank ℂ (fixedSpace h r {1}) : ℝ) / 36^r =
      realIntegral (weight q) r)
    (joint : ∀ r : ℕ, (Module.finrank ℂ (fixedSpace h r Set.univ) : ℝ) / 36^r =
      jointIntegral (weight q) r) :
    Leading (weight q 0) (clockE q) (clockJ q) ∧
    Leading (weight q 0) (fun r => (clockA q r).1) (fun r => (clockA q r).2) ∧
    Share (clockE q) (clockJ q) ∧
    Share (fun r => (clockA q r).1) (fun r => (clockA q r).2) := by
  apply BHP8.Peak.one_external (Nat.pos_of_ne_zero (NeZero.ne q))
  refine ⟨?_, ?_, fun r => (clock_strip h r).1, fun r => (clock_strip h r).2⟩
  · intro r
    rw [clockE, (clock_fields h r).1]
    exact cyclic r
  · intro r
    rw [clockJ, (clock_fields h r).2]
    exact joint r

end Butson.EightMoment.PeakBridge
end
