module

public import BHP9CubicJoint
public import BHT1LetterRanks
public import BHP9ClockGauge
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import BHP9QuarterLimit
import BHT1FixedOnes
import BHT1CompactGroups
import BHC5NormalizedHaar
import BHC5OrdinaryTrace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix

public section

/- The real rank is the one-field descent on the same ordered matrix.
   The circle average is a proved retraction on that tensor fixed space. -/
noncomputable section
namespace BHP9.Packing
open Filter MeasureTheory
open scoped Real Topology
open Butson.SheetMeasure
open Physical (Balanced)
open Moments (tensor tensor_trace)
open Butson.TensorScale.Literal
open Bridge (letters holding mem_holding)

private theorem tensor_cont {J : Type} [Fintype J] [DecidableEq J] (r : ℕ) :
    Continuous (fun X : Matrix J J ℂ => tensor r X) := by
  have m : Continuous (fun X : Matrix J J ℂ => X) := continuous_id
  apply continuous_matrix
  intro i j
  change Continuous (fun X : Matrix J J ℂ => ∏ k : Fin r, X (i k) (j k))
  exact continuous_finsetProd (f := fun k (X : Matrix J J ℂ) => X (i k) (j k))
    Finset.univ (fun k _ => m.matrix_elem _ _)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {ζ : ℂ} (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H)

theorem real_of_SC (six : Fintype.card I = 6) (t : ℝ)
    (S : Spectral (fourth H hz ht hb false) t)
    (C : ((letters 12 H 1)^2 + 1).det = 0) :
    Tendsto (fun r : ℕ => Real.sqrt (r : ℝ) * ((Clock.realDim H r : ℝ) / 36^r))
      atTop (𝓝 (Real.sqrt 3 / (4 * Real.sqrt π))) := by
  let A := action H hz ht hb
  let u := liftLetter H hz ht hb 1
  let : CompactSpace (joint H hz ht hb) := joint_compact H hz ht hb
  have card : Fintype.card (I × I) = 36 := by
    rw [Fintype.card_prod,six]
  have unit : ∀ x, A x ∈ unitary (Matrix (I × I) (I × I) ℂ) :=
    action_unitary H hz ht hb
  have hx := Unitary.star_mul_self_of_mem (unit (u^4))
  have sx : Spectral (A (u^4)) t := S
  obtain ⟨s,hs⟩ := spectrum card hx sx
  have read_u : A u = letters 12 H 1 :=
    congrArg (fun g : Ambient I => g.val)
      (liftLetter_for_readback H hz ht hb 1)
  have neg : Quarter.Minus (A u) := by
    apply (Quarter.minus_iff (A u)).mp
    rw [read_u]
    exact C
  let : MeasurableSpace Circle := borel _
  let : BorelSpace Circle := ⟨rfl⟩
  let : MeasurableMul Circle := inferInstance
  let ν := LocalVolume.uniform Circle
  let : IsProbabilityMeasure ν := LocalVolume.probability Circle
  let : Measure.IsMulLeftInvariant ν := LocalVolume.left Circle
  let : Measure.IsMulRightInvariant ν := inferInstance
  rw [show Real.sqrt 3 / (4 * Real.sqrt π) = BHP8.Peak.alpha / 4 by
    unfold BHP8.Peak.alpha
    have p := Real.pi_pos
    field_simp]
  refine Quarter.leading ν (action_continuous H hz ht hb) unit
    (fixed_vector H hz ht hb) (action_faithful H hz ht hb) card
    u s hs neg (Clock.realDim H) ?_
  intro r
  let V := holding (letters 12 H) {1} r
  have dim : Clock.realDim H r = Module.finrank ℂ V := (Bridge.both hz ht hb r).1.1
  have active (v : (Fin r → I × I) → ℂ) :
      v ∈ V ↔ (tensor r (A u)).mulVec v = v := by
    unfold V
    rw [mem_holding, read_u]
    constructor
    · exact fun h => h 1 (Set.mem_singleton _)
    · intro h w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact h
  rw [dim]
  exact Quarter.formula ν (A u) s hs hx (map_pow A u 4).symm (tensor r)
    (tensor_cont r) V active r (fun X => by rw [tensor_trace])

end BHP9.Packing
end
