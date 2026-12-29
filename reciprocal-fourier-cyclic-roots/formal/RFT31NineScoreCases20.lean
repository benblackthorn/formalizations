module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row20_0 : reading 20 0 = 20 := rfl
theorem row20_1 : reading 20 1 = 20 := rfl
theorem row20_2 : reading 20 2 = 20 := rfl
theorem row20_3 : reading 20 3 = 20 := rfl
theorem row20_4 : reading 20 4 = 20 := rfl
theorem row20_5 : reading 20 5 = 20 := rfl

theorem row20 (u : Fin 6) : reading 20 u = 20 :=
  six (P := fun v => reading 20 v = 20)
    row20_0 row20_1 row20_2 row20_3 row20_4 row20_5 u

theorem row21_0 : reading 21 0 = 21 := rfl
theorem row21_1 : reading 21 1 = 21 := rfl
theorem row21_2 : reading 21 2 = 21 := rfl
theorem row21_3 : reading 21 3 = 21 := rfl
theorem row21_4 : reading 21 4 = 21 := rfl
theorem row21_5 : reading 21 5 = 21 := rfl

theorem row21 (u : Fin 6) : reading 21 u = 21 :=
  six (P := fun v => reading 21 v = 21)
    row21_0 row21_1 row21_2 row21_3 row21_4 row21_5 u

theorem row22_0 : reading 22 0 = 22 := rfl
theorem row22_1 : reading 22 1 = 22 := rfl
theorem row22_2 : reading 22 2 = 22 := rfl
theorem row22_3 : reading 22 3 = 22 := rfl
theorem row22_4 : reading 22 4 = 22 := rfl
theorem row22_5 : reading 22 5 = 22 := rfl

theorem row22 (u : Fin 6) : reading 22 u = 22 :=
  six (P := fun v => reading 22 v = 22)
    row22_0 row22_1 row22_2 row22_3 row22_4 row22_5 u

theorem row23_0 : reading 23 0 = 23 := rfl
theorem row23_1 : reading 23 1 = 23 := rfl
theorem row23_2 : reading 23 2 = 23 := rfl
theorem row23_3 : reading 23 3 = 23 := rfl
theorem row23_4 : reading 23 4 = 23 := rfl
theorem row23_5 : reading 23 5 = 23 := rfl

theorem row23 (u : Fin 6) : reading 23 u = 23 :=
  six (P := fun v => reading 23 v = 23)
    row23_0 row23_1 row23_2 row23_3 row23_4 row23_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
