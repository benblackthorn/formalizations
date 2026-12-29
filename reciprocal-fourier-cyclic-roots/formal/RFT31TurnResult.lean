module

public import RFT31TurnTower
public import RFT31TurnThirtyFive
public import RFT31TernaryCases

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

theorem order38 : atLength 38 :=
  tower (p := 19) (b := 1) (d := 9) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide)

theorem order44 : atLength 44 :=
  tower (p := 11) (b := 2) (d := 5) (by decide) (by decide) (by decide) (by decide)
    rfl (by decide) (by decide) (by decide)

/-- At this stage exactly the two non-self-conjugate lengths remain. -/
theorem reduce_to_two (h14 : atLength 14) (h20 : atLength 20) : through44 :=
  reduce_to_five h14 h20 order35 order38 order44

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
