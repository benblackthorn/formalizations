module

public import BHP8PeakPhysical
public import BHP8PeakModels
public import BHP8PeakProjector
public import Mathlib.Data.ZMod.Units

import BHP8ClockForget
import BHP8CircleDistribution
import BHP8SpinDistribution

public section

/- A single external clock. The cyclic and all-unit compact charts may
   be different. The literal seed certificate, level and anchor are not. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open MeasureTheory Filter
open scoped Real Topology
open Butson.EightMoment.Rotation (Input Mat)
open BHP8.Peak (cut weight weight_live Leading Share)

theorem qualified_rates {q : ℕ} [NeZero q] (h : 8 ∣ q)
    {K L M R W J R₂ W₂ J₂ : Mat Cell} (d : Input K L M R W J R₂ W₂ J₂)
    {C G : Type}
    [Group C] [TopologicalSpace C] [CompactSpace C] [ContinuousMul C]
    [MeasurableSpace C] [OpensMeasurableSpace C] [MeasurableMul C]
    [Group G] [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μC : Measure C) [IsProbabilityMeasure μC] [Measure.IsMulLeftInvariant μC]
    (μG : Measure G) [IsProbabilityMeasure μG] [Measure.IsMulLeftInvariant μG]
    {mCircle : MeasurableSpace Circle} [OpensMeasurableSpace Circle] [MeasurableMul Circle]
    (νC : Measure Circle) [IsProbabilityMeasure νC] [Measure.IsMulRightInvariant νC]
    {mSpin : MeasurableSpace SO3}
    [OpensMeasurableSpace SO3] [MeasurableMul SO3]
    (νG : Measure SO3) [IsProbabilityMeasure νG] [Measure.IsMulRightInvariant νG]
    (A : C →* Mat Cell) (c : CircleModel (dvd_trans (by decide : 4 ∣ 8) h) d A)
    (B' : G →* Mat Cell) (g : SpinModel (dvd_trans (by decide : 4 ∣ 8) h) d B')
    (e : ↥({1} : Set (ZMod q)ˣ) → C) (he : DenseRange (denseWord e))
    (j : ↥(Set.univ : Set (ZMod q)ˣ) → G) (hj : DenseRange (denseWord j))
    (te : ∀ u, (c.c.tick (e u)).val = (↑(u.val⁻¹) : ZMod q).val)
    (tj : ∀ u, (g.c.tick (j u)).val = (↑(u.val⁻¹) : ZMod q).val)
    (ca : ∀ i l, Continuous fun x => A x i l)
    (cb : ∀ i l, Continuous fun x => B' x i l)
    (D : C →* Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (F : G →* Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (cd : ∀ i l, Continuous fun x => D x i l)
    (cf : ∀ i l, Continuous fun x => F x i l)
    (ae : ∀ u, A (e u) = B (ZMod.unitsMap h u.val))
    (bj : ∀ u, B' (j u) = B (ZMod.unitsMap h u.val))
    (de : ∀ u, D (e u) = dial u.val)
    (fj : ∀ u, F (j u) = dial u.val) :
    (∀ r, bareE r = cut 1 r + (bareA r).1 ∧ bareJ r = cut 1 r + (bareA r).2) ∧
    (Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((bareE r : ℝ) / 36^r))
        atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) ∧
      Tendsto (fun r : ℕ => (r : ℝ)^3 * ((bareJ r : ℝ) / 36^r))
        atTop (𝓝 (27 / (4 * π))) ∧
      Leading 1 (fun r => (bareA r).1) (fun r => (bareA r).2) ∧
      Share bareE bareJ ∧ Share (fun r => (bareA r).1) (fun r => (bareA r).2)) ∧
    (∀ r, clockE q r = cut q r + (clockA q r).1 ∧
      clockJ q r = cut q r + (clockA q r).2) ∧
    0 < weight q 0 ∧
    Leading (weight q 0) (clockE q) (clockJ q) ∧
    Leading (weight q 0) (fun r => (clockA q r).1) (fun r => (clockA q r).2) ∧
    Share (clockE q) (clockJ q) ∧
    Share (fun r => (clockA q r).1) (fun r => (clockA q r).2) :=
  ⟨bare_strip,
    from_bare
      (projected_cyclic μC νC h c e he ca ae)
      (projected_joint μG νG h g j hj cb bj),
    clock_strip h, weight_live (Nat.pos_of_ne_zero (NeZero.ne q)),
    from_external h
      (circle_clock_exact μC νC h c e he te ca D cd ae de)
      (spin_clock_exact μG νG h g j hj tj cb F cf bj fj)⟩

end Butson.EightMoment.PeakBridge
end
