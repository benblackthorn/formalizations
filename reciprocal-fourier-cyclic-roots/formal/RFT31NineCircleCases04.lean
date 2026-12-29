module

public import RFT31NineMoveCheck
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Circle

theorem row04_0 : check 4 0 = true := rfl
theorem row04_1 : check 4 1 = true := rfl
theorem row04_2 : check 4 2 = true := rfl
theorem row04_3 : check 4 3 = true := rfl
theorem row04_4 : check 4 4 = true := rfl
theorem row04_5 : check 4 5 = true := rfl

theorem row04 (u : Fin 6) : check 4 u = true :=
  six (P := fun v => check 4 v = true)
    row04_0 row04_1 row04_2 row04_3 row04_4 row04_5 u

theorem row05_0 : check 5 0 = true := rfl
theorem row05_1 : check 5 1 = true := rfl
theorem row05_2 : check 5 2 = true := rfl
theorem row05_3 : check 5 3 = true := rfl
theorem row05_4 : check 5 4 = true := rfl
theorem row05_5 : check 5 5 = true := rfl

theorem row05 (u : Fin 6) : check 5 u = true :=
  six (P := fun v => check 5 v = true)
    row05_0 row05_1 row05_2 row05_3 row05_4 row05_5 u

theorem row06_0 : check 6 0 = true := rfl
theorem row06_1 : check 6 1 = true := rfl
theorem row06_2 : check 6 2 = true := rfl
theorem row06_3 : check 6 3 = true := rfl
theorem row06_4 : check 6 4 = true := rfl
theorem row06_5 : check 6 5 = true := rfl

theorem row06 (u : Fin 6) : check 6 u = true :=
  six (P := fun v => check 6 v = true)
    row06_0 row06_1 row06_2 row06_3 row06_4 row06_5 u

theorem row07_0 : check 7 0 = true := rfl
theorem row07_1 : check 7 1 = true := rfl
theorem row07_2 : check 7 2 = true := rfl
theorem row07_3 : check 7 3 = true := rfl
theorem row07_4 : check 7 4 = true := rfl
theorem row07_5 : check 7 5 = true := rfl

theorem row07 (u : Fin 6) : check 7 u = true :=
  six (P := fun v => check 7 v = true)
    row07_0 row07_1 row07_2 row07_3 row07_4 row07_5 u

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
