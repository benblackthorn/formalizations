module

public import RFT31P17Statement
import RFT31P17Coprime
import RFT31P17Ramified
import Mathlib.GroupTheory.OrderOfElement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

/-- The positive-frequency subset test on both literal P17 shores, with no
enumeration of orders or masks and no bound on the parameter conductor. -/
theorem signed_all_torsion : allTorsion := by
  intro b ξ ω t hξ hω ht
  have h := IsPrimitiveRoot.orderOf t
  by_cases hd : 13 ∣ orderOf t
  · exact ramified_signed b hξ hω h ht.orderOf_pos hd
  · exact coprime_signed b hξ hω h ht.orderOf_pos hd

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
