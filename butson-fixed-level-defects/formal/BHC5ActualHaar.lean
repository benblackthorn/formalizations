module

public import BHT4TowerProfiles

import BHC5ProjectedHaar
public import BHC5CompactSeed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import BHC5PhysicalMoments
public import BHC5CompactPeak

import BHC5NormalizedHaar
import BHT4SeedMoments

public section

/-! Use normalized Haar on the two actual groups and only the
pushforward of the seed measure on the matrix ambient group.
The returned witnesses are the two averaging functionals, not extra
unknown moments. The only seed hypotheses here are closedness and the
literal three operator identities, already supplied for C and G. -/

noncomputable section
open MeasureTheory Filter BHP3Rect BHT4Block.Physical
open scoped Matrix.Norms.Operator Topology
namespace Butson.SheetMeasure.LocalVolume.Hilbert

open Moments

open BHT4Block.Physical renaming dimension → size

/-- Ordinary fixed-space dimension of the seed action before Fourier inflation. -/
@[expose] def seed (H : Subgroup Full) (r : ℕ) : ℝ :=
  (ordinary (phaseRep.comp H.subtype) r : ℝ)

theorem seed_scale (d : ℕ) (f : ℕ → ℝ) (a : ℝ) :
    Profile 1 d f a ↔
      Tendsto (fun r => weight d r * (f r / 100 ^ r)) atTop (𝓝 a) := by
  have e : peak 1 = fun r => (100 : ℝ) ^ r := by
    funext r
    rw [peak, pow_mul]
    norm_num
  rw [Profile, e]

private theorem section_mul (A : Type*) [TopologicalSpace A] [Mul A] [ContinuousMul A]
    [MeasurableSpace A] [BorelSpace A] : MeasurableMul A :=
  ⟨fun _ => (continuous_const.mul continuous_id).measurable,
    fun _ => (continuous_id.mul continuous_const).measurable⟩

variable {P : Type*} [Group P] [Fintype P] [TopologicalSpace P]
    [T2Space P] [IsTopologicalGroup P] [SecondCountableTopology P]
    {q : ℕ} [NeZero q]

/-- Ordinary fixed-space dimension on the subgroup coupling the seed and Fourier factors. -/
@[expose] def liftedSize (L : Subgroup (Full × P))
    (W : P →* Matrix (Partial.Sites q) (Partial.Sites q) ℂ) (r : ℕ) : ℝ :=
  (ordinary (onLift L phaseRep W) r : ℝ)

theorem actual {H : Subgroup Full} (hc : IsClosed (carrier H)) (hu : Regular H)
    {L : Subgroup (Full × P)} (closed : IsClosed (L : Set (Full × P)))
    (image : L.map (MonoidHom.fst Full P) = H)
    (W : P →* Matrix (Partial.Sites q) (Partial.Sites q) ℂ)
    (cw : ∀ i j, Continuous fun t => W t i j) :
    ∃ a : ℝ, 0 < a ∧ Profile 1 (size H) (seed H) a ∧
      ∃ (μ : (L → ℂ) → ℂ) (ν : (Full → ℂ) → ℂ),
        Ordinary L (fun g => meanTrace (phaseRep g)) (fun t => meanTrace (W t))
          μ ν q (size H) (fun r => seed H r / 100 ^ r) (liftedSize L W) a := by
  let : CompactSpace H := seed_compact hc hu
  let : CompactSpace L := lift_compact closed image
  let : MeasurableSpace Full := borel Full
  let : BorelSpace Full := ⟨rfl⟩
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let : SecondCountableTopology Full := full_second
  let : SecondCountableTopology L :=
    TopologicalSpace.secondCountableTopology_induced L (Full × P) Subtype.val
  let : MeasurableMul₂ Full := ⟨continuous_mul.measurable⟩
  let : MeasurableMul₂ L := ⟨continuous_mul.measurable⟩
  let : MeasurableMul H := section_mul H
  let : MeasurableMul L := section_mul L
  let : MeasurableInv L := ⟨continuous_inv.measurable⟩
  let := probability H
  let := probability L
  let := left H
  let := left L
  have sheets := Physical.physical_sheets (uniform L) (uniform H) image closed
  have member (x : L) : x.1.1 ∈ H := by
    rw [← image]
    exact Subgroup.mem_map.mpr ⟨x.1, x.property, rfl⟩
  obtain ⟨atOne, strict⟩ := projected_peak L phaseRep marker_ne
    (fun x => (hu _ (member x)).1) (fun x => (hu _ (member x)).2.1)
    (fun x => faithful x.1.1)
  have ct : Continuous (fun g => meanTrace (phaseRep g)) := by
    change Continuous (fun g => (∑ i : Site, phaseRep g i i) / (Fintype.card Site : ℂ))
    exact (continuous_finsetSum Finset.univ (f := fun i g => phaseRep g i i)
      (fun i _ => ca i i)).div_const _
  obtain ⟨a, ha, limit⟩ := one_seed H hc hu
  refine ⟨a, ha, (seed_scale _ _ _).mpr limit,
    average (uniform L), average (Measure.map (fun x : H => (x : Full)) (uniform H)), ?_⟩
  exact sheets.ordinary_of_peak ct atOne strict
    (lifted_moment L (uniform L) phaseRep W ca cw)
    (seed_moment H (uniform H) phaseRep ca ct.measurable) limit ha

end Butson.SheetMeasure.LocalVolume.Hilbert
end
