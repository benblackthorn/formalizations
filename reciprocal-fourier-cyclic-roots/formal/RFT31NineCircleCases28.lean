module

public import RFT31NineMoveCheck
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Circle

theorem row28_0 : check 28 0 = true := rfl
theorem row28_1 : check 28 1 = true := rfl
theorem row28_2 : check 28 2 = true := rfl
theorem row28_3 : check 28 3 = true := rfl
theorem row28_4 : check 28 4 = true := rfl
theorem row28_5 : check 28 5 = true := rfl

theorem row28 (u : Fin 6) : check 28 u = true :=
  six (P := fun v => check 28 v = true)
    row28_0 row28_1 row28_2 row28_3 row28_4 row28_5 u

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
