module

public import Cyc22PlaneDeck

/-! Exact cyclic border branches of the labelled abstract sign alphabet. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

theorem cyclic_empty_rim : branches cycleCloud copies [] 5 = 0 := by decide

theorem cyclic_first : branches cycleCloud copies [Sum.inl 0] 4 = 3 := by decide

theorem cyclic_second : branches cycleCloud copies [Sum.inl 1] 4 = 3 := by decide

theorem cyclic_third : branches cycleCloud copies [Sum.inl 2] 4 = 3 := by decide

theorem cyclic_first_second :
    branches cycleCloud copies [Sum.inl 1, Sum.inl 0] 3 = 0 := by decide

theorem cyclic_first_third :
    branches cycleCloud copies [Sum.inl 2, Sum.inl 0] 3 = 0 := by decide

theorem cyclic_second_third :
    branches cycleCloud copies [Sum.inl 2, Sum.inl 1] 3 = 0 := by decide

theorem cyclic_tickets : (ticketPlanes cycleCloud).card = 9 := by
  rw [rim_cases, cyclic_empty_rim, cyclic_third, cyclic_second, cyclic_second_third,
    cyclic_first, cyclic_first_third, cyclic_first_second, full_rim (Or.inl rfl)]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
