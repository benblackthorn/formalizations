module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row32_0 : reading 32 0 = 32 := rfl
theorem row32_1 : reading 32 1 = 32 := rfl
theorem row32_2 : reading 32 2 = 32 := rfl
theorem row32_3 : reading 32 3 = 32 := rfl
theorem row32_4 : reading 32 4 = 32 := rfl
theorem row32_5 : reading 32 5 = 32 := rfl

theorem row32 (u : Fin 6) : reading 32 u = 32 :=
  six (P := fun v => reading 32 v = 32)
    row32_0 row32_1 row32_2 row32_3 row32_4 row32_5 u

theorem row33_0 : reading 33 0 = 33 := rfl
theorem row33_1 : reading 33 1 = 33 := rfl
theorem row33_2 : reading 33 2 = 33 := rfl
theorem row33_3 : reading 33 3 = 33 := rfl
theorem row33_4 : reading 33 4 = 33 := rfl
theorem row33_5 : reading 33 5 = 33 := rfl

theorem row33 (u : Fin 6) : reading 33 u = 33 :=
  six (P := fun v => reading 33 v = 33)
    row33_0 row33_1 row33_2 row33_3 row33_4 row33_5 u

theorem row34_0 : reading 34 0 = 34 := rfl
theorem row34_1 : reading 34 1 = 34 := rfl
theorem row34_2 : reading 34 2 = 34 := rfl
theorem row34_3 : reading 34 3 = 34 := rfl
theorem row34_4 : reading 34 4 = 34 := rfl
theorem row34_5 : reading 34 5 = 34 := rfl

theorem row34 (u : Fin 6) : reading 34 u = 34 :=
  six (P := fun v => reading 34 v = 34)
    row34_0 row34_1 row34_2 row34_3 row34_4 row34_5 u

theorem row35_0 : reading 35 0 = 35 := rfl
theorem row35_1 : reading 35 1 = 35 := rfl
theorem row35_2 : reading 35 2 = 35 := rfl
theorem row35_3 : reading 35 3 = 35 := rfl
theorem row35_4 : reading 35 4 = 35 := rfl
theorem row35_5 : reading 35 5 = 35 := rfl

theorem row35 (u : Fin 6) : reading 35 u = 35 :=
  six (P := fun v => reading 35 v = 35)
    row35_0 row35_1 row35_2 row35_3 row35_4 row35_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
