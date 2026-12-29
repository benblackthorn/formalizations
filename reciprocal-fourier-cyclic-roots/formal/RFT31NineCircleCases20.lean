module

public import RFT31NineMoveCheck
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Circle

theorem row20_0 : check 20 0 = true := rfl
theorem row20_1 : check 20 1 = true := rfl
theorem row20_2 : check 20 2 = true := rfl
theorem row20_3 : check 20 3 = true := rfl
theorem row20_4 : check 20 4 = true := rfl
theorem row20_5 : check 20 5 = true := rfl

theorem row20 (u : Fin 6) : check 20 u = true :=
  six (P := fun v => check 20 v = true)
    row20_0 row20_1 row20_2 row20_3 row20_4 row20_5 u

theorem row21_0 : check 21 0 = true := rfl
theorem row21_1 : check 21 1 = true := rfl
theorem row21_2 : check 21 2 = true := rfl
theorem row21_3 : check 21 3 = true := rfl
theorem row21_4 : check 21 4 = true := rfl
theorem row21_5 : check 21 5 = true := rfl

theorem row21 (u : Fin 6) : check 21 u = true :=
  six (P := fun v => check 21 v = true)
    row21_0 row21_1 row21_2 row21_3 row21_4 row21_5 u

theorem row22_0 : check 22 0 = true := rfl
theorem row22_1 : check 22 1 = true := rfl
theorem row22_2 : check 22 2 = true := rfl
theorem row22_3 : check 22 3 = true := rfl
theorem row22_4 : check 22 4 = true := rfl
theorem row22_5 : check 22 5 = true := rfl

theorem row22 (u : Fin 6) : check 22 u = true :=
  six (P := fun v => check 22 v = true)
    row22_0 row22_1 row22_2 row22_3 row22_4 row22_5 u

theorem row23_0 : check 23 0 = true := rfl
theorem row23_1 : check 23 1 = true := rfl
theorem row23_2 : check 23 2 = true := rfl
theorem row23_3 : check 23 3 = true := rfl
theorem row23_4 : check 23 4 = true := rfl
theorem row23_5 : check 23 5 = true := rfl

theorem row23 (u : Fin 6) : check 23 u = true :=
  six (P := fun v => check 23 v = true)
    row23_0 row23_1 row23_2 row23_3 row23_4 row23_5 u

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
