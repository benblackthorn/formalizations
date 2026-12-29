module

public import Order25GapPairPure
import Order25GapPairTriangles
import Order25GapPairMarks
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- The complex joint fixed space at the witness has 65 free unmixed coordinates. Descent gives
rational dimension 65 before dephasing and 16 after it. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

/-- The 65 unmixed values determine all joint solutions for the nonzero-phase witness. -/
def tiltedSamples : ↥(allClocks true) ≃ₗ[ℂ] (Pure → ℂ) where
  toFun x := pureRead x.val
  invFun f := ⟨assemble f 0,pure_insert true f⟩
  left_inv x := by
    apply Subtype.ext
    change assemble (pureRead x.val) 0 = x.val
    have e := assemble_read ((every_edges true x.val).mp x.property 1 (by decide))
    rw [mixed_zero x.property] at e
    exact e
  right_inv f := read_pure f 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tilted_common : Module.finrank ℂ ↥(allClocks true) = 65 := by
  rw [tiltedSamples.finrank_eq,Module.finrank_pi,pure_size]

theorem tilted_full : fullDim (Rat.castHom ℂ) (board true 1) = 65 :=
  (scalar_descent true).2.trans tilted_common

theorem tilted_mark (a d : Axis) : markDim (Rat.castHom ℂ) (board true 1) a d = 16 := by
  have e : markDim (Rat.castHom ℂ) (board true 1) a d + 49 = 16 + 49 :=
    (restore_marks (Rat.castHom ℂ) true a d).symm.trans tilted_full
  exact Nat.add_right_cancel e

end LegendrePairs.Order25.FifthCensus.GapPair
end
