module

public import BHT1CurveOperand
public import BHT1DirectDimensions

import BHT1AxisExchange
import BHT1CompactGroups
import BHT1FixedOnes

public section

/- Compare the plain velocity set before taking its span. Closure is a
   proved consequence for each literal input, not part of Curve.dimension. -/
namespace Butson.TensorScale

open scoped Matrix.Norms.Operator

namespace Curve

variable {G : Type*} [Group G] {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]

omit [Nonempty J] in
theorem velocities_eq (A : G →* Matrix J J ℂ) (hc : IsClosed (Set.range A)) :
    velocities (Set.range A) = (Micro.axes A : Set (Matrix J J ℂ)) := by
  apply Set.ext
  intro X
  exact (Micro.axes_iff_velocity A hc X).symm

omit [Nonempty J] in
theorem span_velocities (A : G →* Matrix J J ℂ) (hc : IsClosed (Set.range A)) :
    Submodule.span ℝ (velocities (Set.range A)) = Micro.axes A := by
  rw [velocities_eq A hc, Submodule.span_eq]

omit [Nonempty J] in
theorem dimension_eq (A : G →* Matrix J J ℂ) (hc : IsClosed (Set.range A)) :
    dimension (Set.range A) = Module.finrank ℝ (Micro.axes A) := by
  rw [dimension, span_velocities A hc]

end Curve

namespace Literal

open Butson.SheetMeasure.Physical (Balanced)

theorem physical_curve_dimensions {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {q : ℕ} [NeZero q] {ξ : ℂ} (H : Matrix I I ℂ)
    (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H) :
    let A := action H hz ht h
    let C := cyclic H hz ht h
    localDim (A.comp C.subtype) = Curve.dimension (Set.range (A.comp C.subtype)) ∧
    localDim A = Curve.dimension (Set.range A) := by
  let A := action H hz ht h
  let C := cyclic H hz ht h
  let : CompactSpace (joint H hz ht h) := joint_compact H hz ht h
  let : CompactSpace ↥C := cyclic_compact H hz ht h
  have ca := action_continuous H hz ht h
  have ha := action_faithful H hz ht h
  have oo := fixed_ones H hz ht h
  have eg := Micro.physical_embeddings A ca oo ha
  have ec := Micro.physical_embeddings (A.comp C.subtype)
    (fun i j => (ca i j).comp (continuous_subtypeVal : Continuous (fun x : ↥C => x.val)))
    (fun x => oo x.val) (fun _ _ e => Subtype.ext (ha e))
  have d := physical_dimensions H hz ht h
  exact ⟨d.1.trans (Curve.dimension_eq (A.comp C.subtype) ec.1.isClosed_range).symm,
    d.2.trans (Curve.dimension_eq A eg.1.isClosed_range).symm⟩

end Literal
end Butson.TensorScale
