module

import BHC5CurveRowsPhysical

public import BHSecantPhysicalStatement
public import BHSecantReturnStatement

import BHSecantPhysicalAction
import BHSecantReturn
import BHSecantOrbitJoint
import BHT1GaugeCut

/-! Full and dephased dimensions for the literal exceptional block matrix.
The marked equations at the origin remove exactly the same phase directions
over the two fields. -/

public section

namespace Butson.Secant

open Orbit LinearDephase TensorScale.Literal.GaugeCut
open BHP3Rect.Numbered (rows defects)
open scoped ComplexConjugate

/-- Transfer the two orbit formulas to the ordered equations and mark the origin. -/
theorem physical_ranks :
    ∀ {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)),
      ((∀ i j, matrix π i j * conj (matrix π i j) = 1) ∧
        (∀ i k, (∑ j, matrix π i j * conj (matrix π k j)) =
          if i = k then (Fintype.card (ZMod p × ZMod p) : ℂ) else 0) ∧
        (∀ i k, (∑ j, matrix π j i * conj (matrix π j k)) =
          if i = k then (Fintype.card (ZMod p × ZMod p) : ℂ) else 0)) ∧
      (∀ i j, matrix π i j ^ p = 1) ∧
      Module.finrank ℝ (SheetMeasure.CurveRows.rows Complex.ofRealHom (matrix π)) = realCount π ∧
      Module.finrank ℚ (SheetMeasure.CurveRows.rows (Rat.castHom ℂ) (matrix π)) =
        rationalCount π ∧
      SheetMeasure.CurveRows.defects (matrix π) (0, 0) =
        (realCount π - (2 * p ^ 2 - 1), rationalCount π - (2 * p ^ 2 - 1)) := by
  intro p _ π
  obtain ⟨balanced, roots⟩ := matrix_butson π
  obtain ⟨realModes, rationalModes⟩ := seed_ranks (blocks π)
  have realRank := (matrix_rank π Complex.ofRealHom).trans (realModes.trans (single_rank π))
  have rationalRank := (matrix_rank π (Rat.castHom ℂ)).trans (rationalModes.trans (rational_rank π))
  rw [SheetMeasure.CurveRows.rows_eq, SheetMeasure.CurveRows.rows_eq,
    SheetMeasure.CurveRows.defects_eq]
  refine ⟨⟨balanced.flat, balanced.rows, balanced.cols⟩, roots, realRank, rationalRank, ?_⟩
  have order : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by
    rw [Fintype.card_prod, ZMod.card, sq]
  rw [defects, (tangent_finrank _ _ (gauge_in balanced Complex.ofRealHom)).2,
    (tangent_finrank _ _ (gauge_in balanced (Rat.castHom ℂ))).2, order, realRank, rationalRank]

end Butson.Secant
