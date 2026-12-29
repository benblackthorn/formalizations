module

public import BHP8PeakModels
public import BHP8PeakPhysical
public import BHP8PeakProjector
public import Mathlib.Data.ZMod.Units

import BHP8SpinAverage
import BHP8PeakTick
import BHP8PeakHaar

import BHP8RotationCompact

public section

attribute [local instance] BHP8Eighth.Canonical.rotation_compact

/- Spin side of the distribution receiver with the one-factor law
   removed. The compact action and generator hypotheses are unchanged. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open MeasureTheory
open Butson.EightMoment.Rotation (Input Mat)
open Butson.TensorScale.Literal.Bridge (holding)
open BHP8.Peak (jointIntegral weight)

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [ContinuousMul G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    {q : ℕ} [NeZero q] {h : 4 ∣ q} {K L M R W J R₂ W₂ J₂ : Mat Cell}
    {d : Input K L M R W J R₂ W₂ J₂} {A : G →* Mat Cell}
    {T : Fin q → ℝ} {weights : Fin 4 → ℝ}
    {mSpin : MeasurableSpace SO3}
    [OpensMeasurableSpace SO3] [MeasurableMul SO3]
    (ν : Measure SO3) [IsProbabilityMeasure ν] [Measure.IsMulRightInvariant ν]

include μ ν

omit [ContinuousMul G] in
theorem spin_slice_exact (c : Coordinates G (SO3 × SO3) q)
    (k : Fin 4) (r : ℕ) :
    (∫ g, spinKernel k (spinCoord (c.angle g).1) (spinCoord (c.angle g).2) ^ r ∂μ) =
      spinValue r k := by
  have hs : Function.Surjective c.angle := by
    intro z
    obtain ⟨g,hg,_⟩ := c.cover z 0
    exact ⟨g,hg⟩
  have ck : Continuous (fun z : SO3 × SO3 =>
      spinKernel k (spinCoord z.1) (spinCoord z.2) ^ r) :=
    ((spin_cont k).comp ((spinCoord_cont.comp continuous_fst).prodMk
      (spinCoord_cont.comp continuous_snd))).pow r
  exact (two_coordinates μ ν c.angle c.cont hs _ ck).trans (Spin.two_used ν k r)

theorem spin_push_exact (m : SpinModel h d A)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (fold : Fold h T weights) (P : G → ℂ) (cp : Continuous P)
    (hp : ∀ g, P g = (T (m.c.tick g) : ℂ)) (r : ℕ) :
    (∫ g, ((A g).trace / 36)^r * P g ∂μ) = (jointIntegral weights r : ℂ) := by
  rw [← gather_spin]
  have c : Continuous fun g => ((A g).trace / 36)^r * P g :=
    (((continuous_matrix (f := fun g => A g) ca).matrix_trace.div_const _).pow r).mul cp
  have ck (k : Fin 4) : Continuous (fun x : SO3 × SO3 =>
      spinKernel k (spinCoord x.1) (spinCoord x.2) ^ r) :=
    ((spin_cont k).comp ((spinCoord_cont.comp continuous_fst).prodMk
      (spinCoord_cont.comp continuous_snd))).pow r
  refine combine_law μ m.c fold _ c
    (fun k x => spinKernel k (spinCoord x.1) (spinCoord x.2) ^ r) ck ?_
    (spinValue r) (fun k => spin_slice_exact μ ν m.c k r)
  intro g
  have e := spin_read d m.a m.b (A g) (m.c.angle g).1 (m.c.angle g).2
    (label h (m.c.tick g)) (m.first_block g) (m.second_block g) (m.finite g)
  rw [e, hp, Complex.ofReal_mul, Complex.ofReal_pow]

theorem spin_clock_exact (h : 8 ∣ q) (m : SpinModel (dvd_trans (by decide : 4 ∣ 8) h) d A)
    (gen : ↥(Set.univ : Set (ZMod q)ˣ) → G) (hd : DenseRange (denseWord gen))
    (ht : ∀ u, (m.c.tick (gen u)).val = (↑(u.val⁻¹) : ZMod q).val)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (D : G →* Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (cd : ∀ i j, Continuous fun g => D g i j)
    (hg : ∀ u, A (gen u) = B (ZMod.unitsMap h u.val))
    (hw : ∀ u, D (gen u) = dial u.val) (r : ℕ) :
    (Module.finrank ℂ (fixedSpace h r Set.univ) : ℝ) / 36^r =
      jointIntegral (weight q) r := by
  refine read_moment (external_average μ h gen hd A ca D cd hg hw r) ?_
  exact spin_push_exact μ ν m ca (clock_fold (dvd_trans (by decide : 4 ∣ 8) h))
    (fun g => (D g).trace) ((continuous_matrix (f := fun g => D g) cd).matrix_trace)
    (clock_trace gen hd m.c ht D cd hw) r

end Butson.EightMoment.PeakBridge
end
