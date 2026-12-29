module

public import BHP8PeakModels
public import BHP8PeakPhysical
public import BHP8PeakProjector
public import Mathlib.Data.ZMod.Units

import BHP8CircleAverage
import BHP8PeakTick
import BHP8PeakHaar

public section

/- Circle side of the distribution receiver, with no affine moment
   hypothesis. The finite tick and continuous angle must be matched. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open MeasureTheory
open Butson.EightMoment.Rotation (Input Mat)
open Butson.TensorScale.Literal.Bridge (holding)
open BHP8.Peak (realIntegral weight)

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    {q : ℕ} [NeZero q] {h : 4 ∣ q} {K L M R W J R₂ W₂ J₂ : Mat Cell}
    {d : Input K L M R W J R₂ W₂ J₂} {A : G →* Mat Cell}
    {T : Fin q → ℝ} {weights : Fin 4 → ℝ}
    {mCircle : MeasurableSpace Circle} [OpensMeasurableSpace Circle] [MeasurableMul Circle]
    (ν : Measure Circle) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

include μ ν

omit [ContinuousMul G] in
theorem circle_slice_exact (c : Coordinates G Circle q)
    (k : Fin 4) (r : ℕ) :
    (∫ g, circleKernel k (circleCoord (c.angle g)) ^ r ∂μ) = circleValue r k := by
  have hs : Function.Surjective c.angle := by
    intro z
    obtain ⟨g,hg,_⟩ := c.cover z 0
    exact ⟨g,hg⟩
  have ck : Continuous (fun s => circleKernel k s ^ r) := (circle_cont k).pow r
  exact (one_coordinate μ ν c.angle c.cont hs
    (fun z => circleKernel k (circleCoord z) ^ r) (ck.comp circleCoord_cont)).trans
      (Round.one_used ν k r)

theorem circle_push_exact (m : CircleModel h d A)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (fold : Fold h T weights) (P : G → ℂ) (cp : Continuous P)
    (hp : ∀ g, P g = (T (m.c.tick g) : ℂ)) (r : ℕ) :
    (∫ g, ((A g).trace / 36)^r * P g ∂μ) = (realIntegral weights r : ℂ) := by
  rw [← gather_circle]
  have c : Continuous fun g => ((A g).trace / 36)^r * P g :=
    (((continuous_matrix (f := fun g => A g) ca).matrix_trace.div_const _).pow r).mul cp
  refine combine_law μ m.c fold _ c (fun k z => circleKernel k (circleCoord z) ^ r)
    (fun k => ((circle_cont k).comp circleCoord_cont).pow r) ?_
    (circleValue r) (fun k => circle_slice_exact μ ν m.c k r)
  intro g
  have e := circle_read d m.a m.b (A g) (m.c.angle g) (label h (m.c.tick g))
    (m.first_block g) (m.second_block g) (m.finite g)
  rw [e, hp, Complex.ofReal_mul, Complex.ofReal_pow]

theorem circle_clock_exact (h : 8 ∣ q) (m : CircleModel (dvd_trans (by decide : 4 ∣ 8) h) d A)
    (gen : ↥({1} : Set (ZMod q)ˣ) → G) (hd : DenseRange (denseWord gen))
    (ht : ∀ u, (m.c.tick (gen u)).val = (↑(u.val⁻¹) : ZMod q).val)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (D : G →* Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (cd : ∀ i j, Continuous fun g => D g i j)
    (hg : ∀ u, A (gen u) = B (ZMod.unitsMap h u.val))
    (hw : ∀ u, D (gen u) = dial u.val) (r : ℕ) :
    (Module.finrank ℂ (fixedSpace h r {1}) : ℝ) / 36^r =
      realIntegral (weight q) r := by
  refine read_moment (external_average μ h gen hd A ca D cd hg hw r) ?_
  exact circle_push_exact μ ν m ca (clock_fold (dvd_trans (by decide : 4 ∣ 8) h))
    (fun g => (D g).trace) ((continuous_matrix (f := fun g => D g) cd).matrix_trace)
    (clock_trace gen hd m.c ht D cd hw) r

end Butson.EightMoment.PeakBridge
end
