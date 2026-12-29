module

public import BHP12FamilyRates
public import BHP3OrderedDefects

import BHT1GaugeCut

public section

/- The anchor may vary with the height. At each height use the same
   ordered index in both scalar fields. No gauge is divided out. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
open Butson.SheetMeasure
open Butson.SheetMeasure.Physical (balanced_tensor)
open Butson.TensorScale.Literal.GaugeCut (gauge_in)
open Butson.LinearDephase (tangent_finrank)
open BHP3Rect.Numbered (defects)

/-- Dephased defect pair of a block seed's tensor power at the chosen anchor word. -/
@[expose] def anchoredPair (π : Family 5) (r : ℕ) (a : Fin r → Axis 5) :=
  defects (Moments.tensor r (board π)) a

theorem same_gauge (π : Family 5) (r : ℕ) (a : Fin r → Axis 5) :
    let g := 2 * Fintype.card (Fin r → Axis 5) - 1
    fullR π r = g + (anchoredPair π r a).1 ∧ fullQ π r = g + (anchoredPair π r a).2 := by
  have h := balanced_tensor (balanced π) r
  have e := tangent_finrank a _ (gauge_in h Complex.ofRealHom)
  have j := tangent_finrank a _ (gauge_in h (Rat.castHom ℂ))
  exact ⟨e.1,j.1⟩

end Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
