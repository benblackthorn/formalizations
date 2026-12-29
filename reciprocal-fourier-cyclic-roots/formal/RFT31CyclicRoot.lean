module

public import RFT31CyclicStatement
import RFT31CyclicOriginal
import RFT31P17Root

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open P17

/-- Fix either actual shore at any torsion parameter. This gives even
full reciprocal-scheme finiteness at the opposite individual weights. -/
theorem opposite_all_torsion : p17AllTorsion := by
  intro b ξ ω t hξ hω ht
  have hu := (IsPrimitiveRoot.orderOf t).norm'_eq_one ht.orderOf_pos.ne'
  exact ⟨fixed_of_opposite b hξ hω hu (signed_all_torsion (!b) ξ ω t hξ hω ht),
    torsion_letter b hξ ht, literal_mate b hξ hu, torsion_letter (!b) hξ ht⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
