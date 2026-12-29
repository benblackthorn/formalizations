module

public import BHP8PeakProjector
public import BHP8SixMoment
public import BHP8SiteFixed
public import Mathlib.Data.ZMod.Units

import BHC5TensorPair
import Mathlib.Topology.Algebra.Monoid

public section

/- Compact models are inputs via their generators. Both factors at the
   clocked action see the SAME point g and the same generating label. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge

open MeasureTheory
open Butson.SheetMeasure.Moments (tensor tensor_trace productAction product_trace)
open Butson.TensorScale.Literal.Bridge (holding mem_holding)

variable {G : Type} [Group G] [TopologicalSpace G]

private theorem tensor_cont (A : G →* Matrix Cell Cell ℂ)
    (ca : ∀ i j, Continuous fun g => A g i j) (r : ℕ) :
    ∀ i j, Continuous fun g => tensor r (A g) i j := by
  intro i j
  change Continuous (fun g => ∏ t : Fin r, A g (i t) (j t))
  exact continuous_finsetProd (f := fun t g => A g (i t) (j t)) Finset.univ
    (fun t _ => ca _ _)

variable [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

variable {q : ℕ} [NeZero q]

/-- Represent one group element simultaneously on the seed power and the Fourier factor. -/
private def together (A : G →* Matrix Cell Cell ℂ)
    (W : G →* Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ) (r : ℕ) :
    G →* Matrix (Site q r) (Site q r) ℂ :=
  (productAction ((tensor r).comp A) W).comp
    (show G →* (G × G) from
      { toFun := fun g => (g,g)
        map_one' := rfl
        map_mul' := fun _ _ => rfl })

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [MeasurableMul G] in
private theorem together_trace (A : G →* Matrix Cell Cell ℂ)
    (W : G →* Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ) (r : ℕ) (g : G) :
    (together A W r g).trace = (A g).trace ^ r * (W g).trace := by
  change (productAction ((tensor r).comp A) W (g,g)).trace = _
  rw [product_trace]
  change (tensor r (A g)).trace * (W g).trace = _
  rw [tensor_trace]

theorem external_average (h : 8 ∣ q) {S : Set (ZMod q)ˣ}
    (gen : S → G) (hd : DenseRange (denseWord gen))
    (A : G →* Matrix Cell Cell ℂ) (ca : ∀ i j, Continuous fun g => A g i j)
    (W : G →* Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ)
    (cw : ∀ i j, Continuous fun g => W g i j)
    (hg : ∀ u : S, A (gen u) = B (ZMod.unitsMap h u.val))
    (hw : ∀ u : S, W (gen u) = dial u.val) (r : ℕ) :
    (((Module.finrank ℂ (fixedSpace h r S) : ℝ) / 36^r : ℝ) : ℂ) =
      ∫ g, ((A g).trace / 36)^r * (W g).trace ∂μ := by
  have c : ∀ i j, Continuous fun g => together A W r g i j := by
    intro i j
    change Continuous fun g => tensor r (A g) i.1 j.1 * W g i.2 j.2
    exact (tensor_cont A ca r _ _).mul (cw _ _)
  have a (u : S) : together A W r (gen u) = coupled h r u.val := by
    ext i j
    change tensor r (A (gen u)) i.1 j.1 * W (gen u) i.2 j.2 =
      tensor r (B (ZMod.unitsMap h u.val)) i.1 j.1 * dial u.val i.2 j.2
    rw [hg,hw]
  have e := word_projector μ gen hd (together A W r) c (coupled h r) a
    (fixedSpace h r S) (Butson.EightMoment.mem_fixed h r S)
  simp only [together_trace] at e
  have d : (fun g => ((A g).trace / 36)^r * (W g).trace) =
      fun g => ((A g).trace ^ r * (W g).trace) / (36 : ℂ)^r := by
    funext g
    rw [div_pow]; ring
  rw [d]
  exact normalized μ _ r (fun g => (A g).trace ^ r * (W g).trace) e

end Butson.EightMoment.PeakBridge
end
