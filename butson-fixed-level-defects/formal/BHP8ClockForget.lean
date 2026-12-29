module

public import BHP8PeakModels
public import BHP8PeakProjector
public import Mathlib.Data.ZMod.Units

import BHP8ClockProject
import BHP8CircleDistribution
import BHP8SpinDistribution

public section

/- The bare moments come from the projected action and its own fixed
   vectors, never by dividing an answer by a positive clock coefficient. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open MeasureTheory
open Butson.EightMoment.Rotation (Input Mat)
open Butson.TensorScale.Literal.Bridge (holding)
open BHP8.Peak (realIntegral jointIntegral)

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    {q : ℕ} [NeZero q] {K L M R W J R₂ W₂ J₂ : Mat Cell}
    {d : Input K L M R W J R₂ W₂ J₂} {A : G →* Mat Cell}

section Cyclic
variable {mCircle : MeasurableSpace Circle} [OpensMeasurableSpace Circle] [MeasurableMul Circle]
    (ν : Measure Circle) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

include μ ν

theorem projected_cyclic (h : 8 ∣ q) (m : CircleModel (dvd_trans (by decide : 4 ∣ 8) h) d A)
    (gen : ↥({1} : Set (ZMod q)ˣ) → G) (hd : DenseRange (denseWord gen))
    (ca : ∀ i j, Continuous fun g => A g i j)
    (hg : ∀ u, A (gen u) = B (ZMod.unitsMap h u.val)) (r : ℕ) :
    (Module.finrank ℂ (holding B {1} r) : ℝ) / 36^r =
      realIntegral (fun _ => 1) r := by
  refine read_moment (projected_average μ h {1} (one_lifts h) gen hd A ca hg r) ?_
  simpa only [mul_one] using circle_push_exact μ ν m.toFour ca bare_fold
    (fun _ => 1) continuous_const (fun _ => by simp) r

end Cyclic

section Joint
variable {mSpin : MeasurableSpace SO3}
    [OpensMeasurableSpace SO3] [MeasurableMul SO3]
    (ν : Measure SO3) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

include μ ν

theorem projected_joint (h : 8 ∣ q) (m : SpinModel (dvd_trans (by decide : 4 ∣ 8) h) d A)
    (gen : ↥(Set.univ : Set (ZMod q)ˣ) → G) (hd : DenseRange (denseWord gen))
    (ca : ∀ i j, Continuous fun g => A g i j)
    (hg : ∀ u, A (gen u) = B (ZMod.unitsMap h u.val)) (r : ℕ) :
    (Module.finrank ℂ (holding B Set.univ r) : ℝ) / 36^r =
      jointIntegral (fun _ => 1) r := by
  refine read_moment (projected_average μ h Set.univ (all_lift h) gen hd A ca hg r) ?_
  simpa only [mul_one] using spin_push_exact μ ν m.toFour ca bare_fold
    (fun _ => 1) continuous_const (fun _ => by simp) r

end Joint
end Butson.EightMoment.PeakBridge
end
