module

public import RFT31NineMoveCheck
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Circle

theorem row12_0 : check 12 0 = true := rfl
theorem row12_1 : check 12 1 = true := rfl
theorem row12_2 : check 12 2 = true := rfl
theorem row12_3 : check 12 3 = true := rfl
theorem row12_4 : check 12 4 = true := rfl
theorem row12_5 : check 12 5 = true := rfl

theorem row12 (u : Fin 6) : check 12 u = true :=
  six (P := fun v => check 12 v = true)
    row12_0 row12_1 row12_2 row12_3 row12_4 row12_5 u

theorem row13_0 : check 13 0 = true := rfl
theorem row13_1 : check 13 1 = true := rfl
theorem row13_2 : check 13 2 = true := rfl
theorem row13_3 : check 13 3 = true := rfl
theorem row13_4 : check 13 4 = true := rfl
theorem row13_5 : check 13 5 = true := rfl

theorem row13 (u : Fin 6) : check 13 u = true :=
  six (P := fun v => check 13 v = true)
    row13_0 row13_1 row13_2 row13_3 row13_4 row13_5 u

theorem row14_0 : check 14 0 = true := rfl
theorem row14_1 : check 14 1 = true := rfl
theorem row14_2 : check 14 2 = true := rfl
theorem row14_3 : check 14 3 = true := rfl
theorem row14_4 : check 14 4 = true := rfl
theorem row14_5 : check 14 5 = true := rfl

theorem row14 (u : Fin 6) : check 14 u = true :=
  six (P := fun v => check 14 v = true)
    row14_0 row14_1 row14_2 row14_3 row14_4 row14_5 u

theorem row15_0 : check 15 0 = true := rfl
theorem row15_1 : check 15 1 = true := rfl
theorem row15_2 : check 15 2 = true := rfl
theorem row15_3 : check 15 3 = true := rfl
theorem row15_4 : check 15 4 = true := rfl
theorem row15_5 : check 15 5 = true := rfl

theorem row15 (u : Fin 6) : check 15 u = true :=
  six (P := fun v => check 15 v = true)
    row15_0 row15_1 row15_2 row15_3 row15_4 row15_5 u

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
