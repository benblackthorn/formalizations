module

public import Cyc22PlaneDeck

/-! Exact transitive border branches, counting the distinct D and E copies as tickets. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

theorem source_empty_rim : branches sourceCloud copies [] 5 = 6 := by decide

theorem source_first : branches sourceCloud copies [Sum.inl 0] 4 = 2 := by decide

theorem source_second : branches sourceCloud copies [Sum.inl 1] 4 = 2 := by decide

theorem source_third : branches sourceCloud copies [Sum.inl 2] 4 = 2 := by decide

theorem source_first_second :
    branches sourceCloud copies [Sum.inl 1, Sum.inl 0] 3 = 1 := by decide

theorem source_first_third :
    branches sourceCloud copies [Sum.inl 2, Sum.inl 0] 3 = 0 := by decide

theorem source_second_third :
    branches sourceCloud copies [Sum.inl 2, Sum.inl 1] 3 = 2 := by decide

theorem source_tickets : (ticketPlanes sourceCloud).card = 15 := by
  rw [rim_cases, source_empty_rim, source_third, source_second, source_second_third,
    source_first, source_first_third, source_first_second, full_rim (Or.inr rfl)]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
