module

public import RFT31NineMoveCheck
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Circle

theorem row24_0 : check 24 0 = true := rfl
theorem row24_1 : check 24 1 = true := rfl
theorem row24_2 : check 24 2 = true := rfl
theorem row24_3 : check 24 3 = true := rfl
theorem row24_4 : check 24 4 = true := rfl
theorem row24_5 : check 24 5 = true := rfl

theorem row24 (u : Fin 6) : check 24 u = true :=
  six (P := fun v => check 24 v = true)
    row24_0 row24_1 row24_2 row24_3 row24_4 row24_5 u

theorem row25_0 : check 25 0 = true := rfl
theorem row25_1 : check 25 1 = true := rfl
theorem row25_2 : check 25 2 = true := rfl
theorem row25_3 : check 25 3 = true := rfl
theorem row25_4 : check 25 4 = true := rfl
theorem row25_5 : check 25 5 = true := rfl

theorem row25 (u : Fin 6) : check 25 u = true :=
  six (P := fun v => check 25 v = true)
    row25_0 row25_1 row25_2 row25_3 row25_4 row25_5 u

theorem row26_0 : check 26 0 = true := rfl
theorem row26_1 : check 26 1 = true := rfl
theorem row26_2 : check 26 2 = true := rfl
theorem row26_3 : check 26 3 = true := rfl
theorem row26_4 : check 26 4 = true := rfl
theorem row26_5 : check 26 5 = true := rfl

theorem row26 (u : Fin 6) : check 26 u = true :=
  six (P := fun v => check 26 v = true)
    row26_0 row26_1 row26_2 row26_3 row26_4 row26_5 u

theorem row27_0 : check 27 0 = true := rfl
theorem row27_1 : check 27 1 = true := rfl
theorem row27_2 : check 27 2 = true := rfl
theorem row27_3 : check 27 3 = true := rfl
theorem row27_4 : check 27 4 = true := rfl
theorem row27_5 : check 27 5 = true := rfl

theorem row27 (u : Fin 6) : check 27 u = true :=
  six (P := fun v => check 27 v = true)
    row27_0 row27_1 row27_2 row27_3 row27_4 row27_5 u

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
