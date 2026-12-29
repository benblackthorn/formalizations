module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row04_0 : reading 4 0 = 4 := rfl
theorem row04_1 : reading 4 1 = 4 := rfl
theorem row04_2 : reading 4 2 = 4 := rfl
theorem row04_3 : reading 4 3 = 4 := rfl
theorem row04_4 : reading 4 4 = 4 := rfl
theorem row04_5 : reading 4 5 = 4 := rfl

theorem row04 (u : Fin 6) : reading 4 u = 4 :=
  six (P := fun v => reading 4 v = 4)
    row04_0 row04_1 row04_2 row04_3 row04_4 row04_5 u

theorem row05_0 : reading 5 0 = 5 := rfl
theorem row05_1 : reading 5 1 = 5 := rfl
theorem row05_2 : reading 5 2 = 5 := rfl
theorem row05_3 : reading 5 3 = 5 := rfl
theorem row05_4 : reading 5 4 = 5 := rfl
theorem row05_5 : reading 5 5 = 5 := rfl

theorem row05 (u : Fin 6) : reading 5 u = 5 :=
  six (P := fun v => reading 5 v = 5)
    row05_0 row05_1 row05_2 row05_3 row05_4 row05_5 u

theorem row06_0 : reading 6 0 = 6 := rfl
theorem row06_1 : reading 6 1 = 6 := rfl
theorem row06_2 : reading 6 2 = 6 := rfl
theorem row06_3 : reading 6 3 = 6 := rfl
theorem row06_4 : reading 6 4 = 6 := rfl
theorem row06_5 : reading 6 5 = 6 := rfl

theorem row06 (u : Fin 6) : reading 6 u = 6 :=
  six (P := fun v => reading 6 v = 6)
    row06_0 row06_1 row06_2 row06_3 row06_4 row06_5 u

theorem row07_0 : reading 7 0 = 7 := rfl
theorem row07_1 : reading 7 1 = 7 := rfl
theorem row07_2 : reading 7 2 = 7 := rfl
theorem row07_3 : reading 7 3 = 7 := rfl
theorem row07_4 : reading 7 4 = 7 := rfl
theorem row07_5 : reading 7 5 = 7 := rfl

theorem row07 (u : Fin 6) : reading 7 u = 7 :=
  six (P := fun v => reading 7 v = 7)
    row07_0 row07_1 row07_2 row07_3 row07_4 row07_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
