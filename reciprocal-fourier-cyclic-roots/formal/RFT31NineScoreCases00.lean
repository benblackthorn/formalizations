module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row00_0 : reading 0 0 = 0 := rfl
theorem row00_1 : reading 0 1 = 0 := rfl
theorem row00_2 : reading 0 2 = 0 := rfl
theorem row00_3 : reading 0 3 = 0 := rfl
theorem row00_4 : reading 0 4 = 0 := rfl
theorem row00_5 : reading 0 5 = 0 := rfl

theorem row00 (u : Fin 6) : reading 0 u = 0 :=
  six (P := fun v => reading 0 v = 0)
    row00_0 row00_1 row00_2 row00_3 row00_4 row00_5 u

theorem row01_0 : reading 1 0 = 1 := rfl
theorem row01_1 : reading 1 1 = 1 := rfl
theorem row01_2 : reading 1 2 = 1 := rfl
theorem row01_3 : reading 1 3 = 1 := rfl
theorem row01_4 : reading 1 4 = 1 := rfl
theorem row01_5 : reading 1 5 = 1 := rfl

theorem row01 (u : Fin 6) : reading 1 u = 1 :=
  six (P := fun v => reading 1 v = 1)
    row01_0 row01_1 row01_2 row01_3 row01_4 row01_5 u

theorem row02_0 : reading 2 0 = 2 := rfl
theorem row02_1 : reading 2 1 = 2 := rfl
theorem row02_2 : reading 2 2 = 2 := rfl
theorem row02_3 : reading 2 3 = 2 := rfl
theorem row02_4 : reading 2 4 = 2 := rfl
theorem row02_5 : reading 2 5 = 2 := rfl

theorem row02 (u : Fin 6) : reading 2 u = 2 :=
  six (P := fun v => reading 2 v = 2)
    row02_0 row02_1 row02_2 row02_3 row02_4 row02_5 u

theorem row03_0 : reading 3 0 = 3 := rfl
theorem row03_1 : reading 3 1 = 3 := rfl
theorem row03_2 : reading 3 2 = 3 := rfl
theorem row03_3 : reading 3 3 = 3 := rfl
theorem row03_4 : reading 3 4 = 3 := rfl
theorem row03_5 : reading 3 5 = 3 := rfl

theorem row03 (u : Fin 6) : reading 3 u = 3 :=
  six (P := fun v => reading 3 v = 3)
    row03_0 row03_1 row03_2 row03_3 row03_4 row03_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
