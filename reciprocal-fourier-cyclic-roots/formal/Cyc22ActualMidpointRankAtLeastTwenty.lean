module

public import Cyc22ActualMixedCapTenParityObstruction
public import Mathlib.Data.Finset.Sum

public section

/-! The actual tagged C22 midpoint rank floor on a proper balanced cyclic flat of literal width
11+11. The gap below twenty is impossible; rank twenty itself is not excluded here. No circuit
or family enumeration claim. -/

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22Actual_midpoint_centralRank_ge_twenty
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11) :
    20 ≤ (c22PhysicalProjectiveDecone q).centralRank E := by
  have hCard : E.card = 22 := by
    rw [← Finset.card_toLeft_add_card_toRight,hLeft,hRight]
  by_contra h
  exact c22Actual_midpoint_rankGap_false_of_mixedCapTenParityObstruction
    q E hCyc hLeft hRight (c22ActualMixedCapTenParityObstruction_holds q) (by omega)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
