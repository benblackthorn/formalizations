module

public import BHP8PanelBlend
public import BHP8CartesianAction

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul

public section

/- One construction for the two charts. The synthesis uses exactly the
   axes expanded by the corresponding frame, not a shared alignment
   between the cyclic and the two-angle models. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Panel

open Butson.EightMoment.Rotation (Mat block Projection Triple)
open Butson.EightMoment.Rotation.Circles (Frame atom Point e f j)
open Butson.EightMoment.Rotation.Circles.Cartesian (op atRow)

open Butson.EightMoment.Rotation.Circles.Cartesian renaming Board → MatReal

variable {K R : Mat Cell} {c t : ℝ}
    (s : Frame c t) (b : Poles R) (T : Triple R ≃ₗ[ℂ] block K)

theorem blend_onto : Function.Surjective (blend s b) := by
  intro w
  refine ⟨pack s b w.1 e + pack s b w.2.1 f + pack s b w.2.2 j,?_⟩
  rw [map_add, map_add, blend_pack, blend_pack, blend_pack]
  exact Butson.EightMoment.Rotation.Circles.span w

private theorem op_column (A : MatReal) (l k : Fin 3) :
    coord (op A (axis l)) k = A k l := by
  exact Butson.EightMoment.Rotation.Circles.Cartesian.probe A k l

theorem blend_copies (A : MatReal) (l : TripleIndex) :
    blend s b ((copies 1 A).mulVec (Pi.single l 1)) =
      atom (b l.1) (s.xyz (op A (axis l.2))) := by
  rw [Matrix.mulVec_single_one]
  change (∑ i : TripleIndex, copies 1 A i l • atom (b i.1) (s.xyz (axis i.2))) = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single l.1]
  · rw [← spread s (b l.1) (op A (axis l.2))]
    simp only [copies, Matrix.of_apply, ite_true, one_mul, op_column]
  · intro i _ hi
    simp [copies, hi]
  · simp

private theorem onto : Function.Surjective (T.toLinearMap.comp (blend s b)) := by
  intro y
  obtain ⟨w,hw⟩ := T.surjective y
  obtain ⟨x,hx⟩ := blend_onto s b w
  exact ⟨x, (congrArg T hx).trans hw⟩

/-- Transport the three Cartesian copies through the chosen axis basis to obtain a block frame. -/
def frame (p : Projection K 9) : SplitFrame K :=
  materialize p (T.toLinearMap.comp (blend s b)) (onto s b T)

theorem frame_apply (p : Projection K 9) (x : Lane) :
    (frame s b T p).embed.mulVec x = (T (blend s b x)).val :=
  materialize_apply p _ (onto s b T) x

theorem frame_moves (p : Projection K 9) {X : Mat Cell} {A : MatReal}
    (h : ∀ (z : block R) (x : Point), X.mulVec (T (atom z (s.xyz x))).val =
      (T (atom z (s.xyz (op A x)))).val) :
    X * (frame s b T p).embed = (frame s b T p).embed * copies 1 A := by
  apply Matrix.ext_of_mulVec_single
  intro l
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      frame_apply, frame_apply, blend_single, blend_copies]
  exact h _ _

end Butson.EightMoment.PeakBridge.Panel
end
