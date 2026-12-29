module

import RFT41CaptureRecover
public import RFT41SliceRoundtrip

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

variable (hj : P.j ≠ d) {a : E} (ha : L d a = 1)
  {u : Wall L d} (hu : traceMap L d (L P.j) u = 1)

/-- Patch on the wall with the retained gauge label. -/
noncomputable abbrev slicePatch (hj : P.j ≠ d) (hu : traceMap L d (L P.j) u = 1) :
    Patch (sliced L d) := ⟨⟨P.j, hj⟩, u, hu⟩

/-- Correspondence between slice roots and normalized solutions on the wall. -/
noncomputable abbrev onWall (ha : L d a = 1) :
    View (sliceRows P d) (slicePatch P d hj hu) (oldW P d hj) where
  observe S _ _ :=
    { toFun := sliceNormal P d hj ha
      invFun := slicePoint P d hj ha
      left_inv := undo_slice P d hj ha
      right_inv := redo_slice P d hj ha }
  natural := by
    intro A B _ _ _ _ g p
    exact slice_change P d hj ha g p

/-- No old labels have been merged, even if their restrictions coincide. -/
noncomputable abbrev restriction (ha : L d a = 1) (hu : traceMap L d (L P.j) u = 1) :
    CoordRing (sliceRows P d) ≃ₐ[ℂ] (slicePatch P d hj hu).Scheme (oldW P d hj) :=
  (onWall P d hj hu ha).quotient (direction_total (lower P d hj).j)

theorem restriction_exists (hd : L d ≠ 0) (hg : traceMap L d (L P.j) ≠ 0) :
    ∃ Q : Patch (sliced L d), Q.j = (lower P d hj).j ∧
      Nonempty (CoordRing (sliceRows P d) ≃ₐ[ℂ] Q.Scheme (oldW P d hj)) := by
  obtain ⟨a, ha⟩ := choose_test d hd
  have h : sliced L d (lower P d hj).j ≠ 0 := hg
  obtain ⟨v, hv⟩ := choose_test (L := sliced L d) (lower P d hj).j h
  exact ⟨slicePatch P d hj (u := v) hv, rfl, ⟨restriction P d hj (u := v) ha hv⟩⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
