module

public import Cyc22TwelveEightInverse

/-! Count the original majority-eight, double-free branch by the ordered three-subset bijection. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

attribute [local irreducible] tickets blocks

theorem count (q : C22ProjectiveRoot) : (branch q 8 0).card = 9680 := by
  rw [← represented q, Finset.card_image_of_injOn encode_injective, ticket_size]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
