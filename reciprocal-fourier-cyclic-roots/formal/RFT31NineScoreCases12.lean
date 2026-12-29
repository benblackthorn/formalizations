module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row12_0 : reading 12 0 = 12 := rfl
theorem row12_1 : reading 12 1 = 12 := rfl
theorem row12_2 : reading 12 2 = 12 := rfl
theorem row12_3 : reading 12 3 = 12 := rfl
theorem row12_4 : reading 12 4 = 12 := rfl
theorem row12_5 : reading 12 5 = 12 := rfl

theorem row12 (u : Fin 6) : reading 12 u = 12 :=
  six (P := fun v => reading 12 v = 12)
    row12_0 row12_1 row12_2 row12_3 row12_4 row12_5 u

theorem row13_0 : reading 13 0 = 13 := rfl
theorem row13_1 : reading 13 1 = 13 := rfl
theorem row13_2 : reading 13 2 = 13 := rfl
theorem row13_3 : reading 13 3 = 13 := rfl
theorem row13_4 : reading 13 4 = 13 := rfl
theorem row13_5 : reading 13 5 = 13 := rfl

theorem row13 (u : Fin 6) : reading 13 u = 13 :=
  six (P := fun v => reading 13 v = 13)
    row13_0 row13_1 row13_2 row13_3 row13_4 row13_5 u

theorem row14_0 : reading 14 0 = 14 := rfl
theorem row14_1 : reading 14 1 = 14 := rfl
theorem row14_2 : reading 14 2 = 14 := rfl
theorem row14_3 : reading 14 3 = 14 := rfl
theorem row14_4 : reading 14 4 = 14 := rfl
theorem row14_5 : reading 14 5 = 14 := rfl

theorem row14 (u : Fin 6) : reading 14 u = 14 :=
  six (P := fun v => reading 14 v = 14)
    row14_0 row14_1 row14_2 row14_3 row14_4 row14_5 u

theorem row15_0 : reading 15 0 = 15 := rfl
theorem row15_1 : reading 15 1 = 15 := rfl
theorem row15_2 : reading 15 2 = 15 := rfl
theorem row15_3 : reading 15 3 = 15 := rfl
theorem row15_4 : reading 15 4 = 15 := rfl
theorem row15_5 : reading 15 5 = 15 := rfl

theorem row15 (u : Fin 6) : reading 15 u = 15 :=
  six (P := fun v => reading 15 v = 15)
    row15_0 row15_1 row15_2 row15_3 row15_4 row15_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
