module

public import Cyc22EraseLiveBillRoles
public import Cyc22L198Reading
public import Cyc22NativeNearbyStatements

public section

namespace RF.CyclicRootRoles.T51
open scoped Classical
noncomputable section

/-- The same generic degree on a nonempty polynomial open in the whole
    balanced complex weight space. -/
@[expose] def GenericDegree : Prop :=
  ∃ P : MvPolynomial At22.Mark ℂ, At22.degreeOpen P 495308262856

/-- The original balanced flats on which the nearby clause is quantified. -/
@[expose] def BoundaryRoster : Finset (Finset RFNativeNearby.Mark) :=
  Finset.univ.filter RFNativeNearby.balancedConnectedProper

/-- The printed cyclic-root lengths and generic boundary assertion,
    with the punctured nearby clause retained on the original labels. -/
@[expose] def PrintedFull : Prop :=
  Length14 8464344 ∧ Length22 495304294056 ∧ GenericDegree ∧
    BoundaryRoster.card = 3968800 ∧ RFNativeNearby.claim

end
end RF.CyclicRootRoles.T51
