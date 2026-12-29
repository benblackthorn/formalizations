module

public import Cyc22PlaneCyclicTickets
public import Cyc22PlaneSourceTickets

/-! The ordered physical plane field via the two independently certified ticket counts. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

theorem plane_count (q : C22ProjectiveRoot) :
    ((majorSix q).filter fun p => doubles p.2 = 0).card = 94380 := by
  rw [actual_by_tickets, cyclic_tickets, source_tickets]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
