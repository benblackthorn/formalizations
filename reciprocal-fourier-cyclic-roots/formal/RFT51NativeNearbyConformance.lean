module

public import Cyc22NativeNearbyStatements
public import Cyc22L198ArchivedStatement

import Cyc22L198ArchivedNearbyLoss

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.T51

open RFPalomar.Boundary (cyclicArrangement)
open At22.Nearby (archived_simple_boundary_loss)

/-- The native guard has exactly the original labelled archive members. -/
theorem native_guard_iff_archive (R : Finset RFNativeNearby.Mark) :
    RFNativeNearby.balancedConnectedProper R ↔ R ∈ (cyclicArrangement 22).balancedFlats := by
  simp only [RFPalomar.Boundary.balancedFlats, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact Iff.rfl

/-- The same original point, perturbation, ball and unreduced cleared
    polynomial local algebra, with only the statement vocabulary changed. -/
theorem native_nearby_conformance : RFNativeNearby.claim := by
  unfold RFNativeNearby.claim
  intro R flat
  have axes : (fun a b : Fin 22 =>
      @ite ℂ (b = a) (Classical.propDecidable (b = a)) 1 0) =
      RFPalomar.Boundary.axis := by
    funext a b
    unfold RFPalomar.Boundary.axis
    by_cases h : b = a
    · subst b
      rw [ite_eq_left rfl, Legendre.Kary.Signed.Laurent.FourierNewton.coordinateVector_same]
    · rw [ite_eq_right h, Legendre.Kary.Signed.Laurent.FourierNewton.coordinateVector_of_ne h]
  unfold RFNativeNearby.pointwise
  rw [axes]
  exact archived_simple_boundary_loss R ((native_guard_iff_archive R).mp flat)

end RF.CyclicRootRoles.T51
