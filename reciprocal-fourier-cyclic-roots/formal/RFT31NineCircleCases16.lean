module

public import RFT31NineMoveCheck
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Circle

theorem row16_0 : check 16 0 = true := rfl
theorem row16_1 : check 16 1 = true := rfl
theorem row16_2 : check 16 2 = true := rfl
theorem row16_3 : check 16 3 = true := rfl
theorem row16_4 : check 16 4 = true := rfl
theorem row16_5 : check 16 5 = true := rfl

theorem row16 (u : Fin 6) : check 16 u = true :=
  six (P := fun v => check 16 v = true)
    row16_0 row16_1 row16_2 row16_3 row16_4 row16_5 u

theorem row17_0 : check 17 0 = true := rfl
theorem row17_1 : check 17 1 = true := rfl
theorem row17_2 : check 17 2 = true := rfl
theorem row17_3 : check 17 3 = true := rfl
theorem row17_4 : check 17 4 = true := rfl
theorem row17_5 : check 17 5 = true := rfl

theorem row17 (u : Fin 6) : check 17 u = true :=
  six (P := fun v => check 17 v = true)
    row17_0 row17_1 row17_2 row17_3 row17_4 row17_5 u

theorem row18_0 : check 18 0 = true := rfl
theorem row18_1 : check 18 1 = true := rfl
theorem row18_2 : check 18 2 = true := rfl
theorem row18_3 : check 18 3 = true := rfl
theorem row18_4 : check 18 4 = true := rfl
theorem row18_5 : check 18 5 = true := rfl

theorem row18 (u : Fin 6) : check 18 u = true :=
  six (P := fun v => check 18 v = true)
    row18_0 row18_1 row18_2 row18_3 row18_4 row18_5 u

theorem row19_0 : check 19 0 = true := rfl
theorem row19_1 : check 19 1 = true := rfl
theorem row19_2 : check 19 2 = true := rfl
theorem row19_3 : check 19 3 = true := rfl
theorem row19_4 : check 19 4 = true := rfl
theorem row19_5 : check 19 5 = true := rfl

theorem row19 (u : Fin 6) : check 19 u = true :=
  six (P := fun v => check 19 v = true)
    row19_0 row19_1 row19_2 row19_3 row19_4 row19_5 u

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
