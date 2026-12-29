module

public import BHP9GridStripe
public import BHP9ClockGauge
public import BHP9ClockBounds
public import BHT1LiteralGroup

import BHP9GridRate
import BHT1FixedOnes
import BHT1CompactGroups
import BHC5NormalizedHaar
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

public section

/- The compact representation and the two-field comparison are the ones
   attached to the same H. Only an actual separated joint mesh is left. -/
noncomputable section
namespace BHP9.Packing
open MeasureTheory
open Butson.SheetMeasure
open Butson.TensorScale.Literal
open Physical (Balanced)
open Moments (ordinary)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {H : Matrix I I ℂ} {ζ : ℂ}

theorem physical_upper (six : Fintype.card I = 6)
    (hz : IsPrimitiveRoot ζ 12) (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H)
    {D : ℝ} (hd : 0 < D) (mesh : Mesh (chord (action H hz ht hb)) D) :
    Clock.Upper (Clock.jointDim H) := by
  let : CompactSpace (joint H hz ht hb) := joint_compact H hz ht hb
  let : SecondCountableTopology (joint H hz ht hb) := joint_second H hz ht hb
  let : MeasurableSpace (joint H hz ht hb) := borel _
  let : BorelSpace (joint H hz ht hb) := ⟨rfl⟩
  let : MeasurableMul (joint H hz ht hb) := inferInstance
  let μ := LocalVolume.uniform (joint H hz ht hb)
  let : IsProbabilityMeasure μ := LocalVolume.probability (joint H hz ht hb)
  let : Measure.IsMulLeftInvariant μ := LocalVolume.left (joint H hz ht hb)
  have card : Fintype.card (I × I) = 36 := by
    rw [Fintype.card_prod, six]
  have bind : Clock.jointDim H = ordinary (action H hz ht hb) := by
    funext r
    have e : (Clock.jointDim H r : ℝ) = (ordinary (action H hz ht hb) r : ℝ) :=
      congrFun (ordinary_ranks H hz ht hb).2 r
    exact_mod_cast e
  rw [bind]
  exact ordinary_upper μ (action H hz ht hb) (action_continuous H hz ht hb) card
    (ones_geometry _ card (action_unitary H hz ht hb) (fixed_ones H hz ht hb)) hd mesh

end BHP9.Packing
end
