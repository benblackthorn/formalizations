module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row08_0 : reading 8 0 = 8 := rfl
theorem row08_1 : reading 8 1 = 8 := rfl
theorem row08_2 : reading 8 2 = 8 := rfl
theorem row08_3 : reading 8 3 = 8 := rfl
theorem row08_4 : reading 8 4 = 8 := rfl
theorem row08_5 : reading 8 5 = 8 := rfl

theorem row08 (u : Fin 6) : reading 8 u = 8 :=
  six (P := fun v => reading 8 v = 8)
    row08_0 row08_1 row08_2 row08_3 row08_4 row08_5 u

theorem row09_0 : reading 9 0 = 9 := rfl
theorem row09_1 : reading 9 1 = 9 := rfl
theorem row09_2 : reading 9 2 = 9 := rfl
theorem row09_3 : reading 9 3 = 9 := rfl
theorem row09_4 : reading 9 4 = 9 := rfl
theorem row09_5 : reading 9 5 = 9 := rfl

theorem row09 (u : Fin 6) : reading 9 u = 9 :=
  six (P := fun v => reading 9 v = 9)
    row09_0 row09_1 row09_2 row09_3 row09_4 row09_5 u

theorem row10_0 : reading 10 0 = 10 := rfl
theorem row10_1 : reading 10 1 = 10 := rfl
theorem row10_2 : reading 10 2 = 10 := rfl
theorem row10_3 : reading 10 3 = 10 := rfl
theorem row10_4 : reading 10 4 = 10 := rfl
theorem row10_5 : reading 10 5 = 10 := rfl

theorem row10 (u : Fin 6) : reading 10 u = 10 :=
  six (P := fun v => reading 10 v = 10)
    row10_0 row10_1 row10_2 row10_3 row10_4 row10_5 u

theorem row11_0 : reading 11 0 = 11 := rfl
theorem row11_1 : reading 11 1 = 11 := rfl
theorem row11_2 : reading 11 2 = 11 := rfl
theorem row11_3 : reading 11 3 = 11 := rfl
theorem row11_4 : reading 11 4 = 11 := rfl
theorem row11_5 : reading 11 5 = 11 := rfl

theorem row11 (u : Fin 6) : reading 11 u = 11 :=
  six (P := fun v => reading 11 v = 11)
    row11_0 row11_1 row11_2 row11_3 row11_4 row11_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
