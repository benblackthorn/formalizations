module

public import RFT31NineMoveCheck
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Circle

theorem row00_0 : check 0 0 = true := rfl
theorem row00_1 : check 0 1 = true := rfl
theorem row00_2 : check 0 2 = true := rfl
theorem row00_3 : check 0 3 = true := rfl
theorem row00_4 : check 0 4 = true := rfl
theorem row00_5 : check 0 5 = true := rfl

theorem row00 (u : Fin 6) : check 0 u = true :=
  six (P := fun v => check 0 v = true)
    row00_0 row00_1 row00_2 row00_3 row00_4 row00_5 u

theorem row01_0 : check 1 0 = true := rfl
theorem row01_1 : check 1 1 = true := rfl
theorem row01_2 : check 1 2 = true := rfl
theorem row01_3 : check 1 3 = true := rfl
theorem row01_4 : check 1 4 = true := rfl
theorem row01_5 : check 1 5 = true := rfl

theorem row01 (u : Fin 6) : check 1 u = true :=
  six (P := fun v => check 1 v = true)
    row01_0 row01_1 row01_2 row01_3 row01_4 row01_5 u

theorem row02_0 : check 2 0 = true := rfl
theorem row02_1 : check 2 1 = true := rfl
theorem row02_2 : check 2 2 = true := rfl
theorem row02_3 : check 2 3 = true := rfl
theorem row02_4 : check 2 4 = true := rfl
theorem row02_5 : check 2 5 = true := rfl

theorem row02 (u : Fin 6) : check 2 u = true :=
  six (P := fun v => check 2 v = true)
    row02_0 row02_1 row02_2 row02_3 row02_4 row02_5 u

theorem row03_0 : check 3 0 = true := rfl
theorem row03_1 : check 3 1 = true := rfl
theorem row03_2 : check 3 2 = true := rfl
theorem row03_3 : check 3 3 = true := rfl
theorem row03_4 : check 3 4 = true := rfl
theorem row03_5 : check 3 5 = true := rfl

theorem row03 (u : Fin 6) : check 3 u = true :=
  six (P := fun v => check 3 v = true)
    row03_0 row03_1 row03_2 row03_3 row03_4 row03_5 u

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
