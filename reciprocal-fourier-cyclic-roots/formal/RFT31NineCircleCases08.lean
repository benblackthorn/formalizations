module

public import RFT31NineMoveCheck
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Circle

theorem row08_0 : check 8 0 = true := rfl
theorem row08_1 : check 8 1 = true := rfl
theorem row08_2 : check 8 2 = true := rfl
theorem row08_3 : check 8 3 = true := rfl
theorem row08_4 : check 8 4 = true := rfl
theorem row08_5 : check 8 5 = true := rfl

theorem row08 (u : Fin 6) : check 8 u = true :=
  six (P := fun v => check 8 v = true)
    row08_0 row08_1 row08_2 row08_3 row08_4 row08_5 u

theorem row09_0 : check 9 0 = true := rfl
theorem row09_1 : check 9 1 = true := rfl
theorem row09_2 : check 9 2 = true := rfl
theorem row09_3 : check 9 3 = true := rfl
theorem row09_4 : check 9 4 = true := rfl
theorem row09_5 : check 9 5 = true := rfl

theorem row09 (u : Fin 6) : check 9 u = true :=
  six (P := fun v => check 9 v = true)
    row09_0 row09_1 row09_2 row09_3 row09_4 row09_5 u

theorem row10_0 : check 10 0 = true := rfl
theorem row10_1 : check 10 1 = true := rfl
theorem row10_2 : check 10 2 = true := rfl
theorem row10_3 : check 10 3 = true := rfl
theorem row10_4 : check 10 4 = true := rfl
theorem row10_5 : check 10 5 = true := rfl

theorem row10 (u : Fin 6) : check 10 u = true :=
  six (P := fun v => check 10 v = true)
    row10_0 row10_1 row10_2 row10_3 row10_4 row10_5 u

theorem row11_0 : check 11 0 = true := rfl
theorem row11_1 : check 11 1 = true := rfl
theorem row11_2 : check 11 2 = true := rfl
theorem row11_3 : check 11 3 = true := rfl
theorem row11_4 : check 11 4 = true := rfl
theorem row11_5 : check 11 5 = true := rfl

theorem row11 (u : Fin 6) : check 11 u = true :=
  six (P := fun v => check 11 v = true)
    row11_0 row11_1 row11_2 row11_3 row11_4 row11_5 u

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
