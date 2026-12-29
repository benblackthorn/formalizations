module

public import BHC5WordCells
public import BHC5LiteralSheets
public import Mathlib.LinearAlgebra.Dimension.Finrank

import BHC5RealRows

public section

/-! The unprimed real and rational dimensions, not assumptions on
their asymptotics. These use exactly the groups acting in the moments. -/

noncomputable section
open BHP3Rect BHT4Block.Physical
open scoped Matrix.Norms.Operator
namespace Butson.SheetMeasure.LocalVolume.Hilbert

open Moments

/-- Restrict a linear equivalence to subspaces characterized by matching membership conditions. -/
private def restrictTo {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (e : V ≃ₗ[ℂ] W)
    (T : Submodule ℂ V) (U : Submodule ℂ W) (h : ∀ x, x ∈ T ↔ e x ∈ U) :
    T ≃ₗ[ℂ] U where
  toFun x := ⟨e x, (h x).mp x.property⟩
  invFun y := ⟨e.symm y, (h (e.symm y)).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)
  map_add' x y := Subtype.ext (map_add e x.val y.val)
  map_smul' c x := Subtype.ext (map_smul e c x.val)

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) {q : ℕ} [NeZero q] {ξ : ℂ}
    (hz : IsPrimitiveRoot ξ q) (h : 5 ∣ q) (r : ℕ)

/-- Inflated tower formed using the prescribed primitive roots for both factors. -/
@[expose] def input (q : ℕ) [NeZero q] (ξ : ℂ) (r : ℕ) :=
  Physical.tower q r (Integral.powers ζ hζ.pow_eq_one) ξ

include h in
theorem real_full :
    (Module.finrank ℝ (Numbered.rows Complex.ofRealHom (input ζ hζ q ξ r)) : ℝ) =
    liftedSize (first ζ hζ q) (letters hz) r := by
  let T := Numbered.rows (RingHom.id ℂ) (input ζ hζ q ξ r)
  let U := fixed ((tensor r).comp (onLift (first ζ hζ q) phaseRep (letters hz)))
  have iffRow (Y : Matrix (Physical.Word q r) (Physical.Word q r) ℂ) :
      Y ∈ T ↔ Physical.align q r Y ∈ U := by
    have e := Physical.unit_rows hζ hz h 1 Y
    rw [Physical.twist_one h] at e
    exact e.trans (first_fixed ζ hζ hz h r (Physical.align q r Y)).symm
  have same := (restrictTo (Physical.align q r) T U iffRow).finrank_eq
  exact congrArg (fun n : ℕ => (n : ℝ))
    ((Cyclo.real_dimension (input ζ hζ q ξ r)).trans same)

theorem rational_full :
    (Module.finrank ℚ (Numbered.rows (Rat.castHom ℂ) (input ζ hζ q ξ r)) : ℝ) =
    liftedSize (joint ζ hζ h) (letters hz) r := by
  let T := Cyclo.stack q (input ζ hζ q ξ r)
  let U := fixed ((tensor r).comp (onLift (joint ζ hζ h) phaseRep (letters hz)))
  have iffRow (Y : Matrix (Physical.Word q r) (Physical.Word q r) ℂ) :
      Y ∈ T ↔ Physical.align q r Y ∈ U := by
    refine Iff.trans ?_ (joint_fixed ζ hζ hz h r (Physical.align q r Y)).symm
    change (∀ u : (ZMod q)ˣ, Y ∈ Numbered.rows (RingHom.id ℂ)
      (Cyclo.twist (input ζ hζ q ξ r) u)) ↔ _
    exact forall_congr' (fun u => Physical.unit_rows hζ hz h u Y)
  have same := (restrictTo (Physical.align q r) T U iffRow).finrank_eq
  exact congrArg (fun n : ℕ => (n : ℝ))
    ((Cyclo.rational_dimension hz (input ζ hζ q ξ r)
      (Physical.tower_upper hζ hz h)).trans same)

end Butson.SheetMeasure.LocalVolume.Hilbert
end
