module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row28_0 : reading 28 0 = 28 := rfl
theorem row28_1 : reading 28 1 = 28 := rfl
theorem row28_2 : reading 28 2 = 28 := rfl
theorem row28_3 : reading 28 3 = 28 := rfl
theorem row28_4 : reading 28 4 = 28 := rfl
theorem row28_5 : reading 28 5 = 28 := rfl

theorem row28 (u : Fin 6) : reading 28 u = 28 :=
  six (P := fun v => reading 28 v = 28)
    row28_0 row28_1 row28_2 row28_3 row28_4 row28_5 u

theorem row29_0 : reading 29 0 = 29 := rfl
theorem row29_1 : reading 29 1 = 29 := rfl
theorem row29_2 : reading 29 2 = 29 := rfl
theorem row29_3 : reading 29 3 = 29 := rfl
theorem row29_4 : reading 29 4 = 29 := rfl
theorem row29_5 : reading 29 5 = 29 := rfl

theorem row29 (u : Fin 6) : reading 29 u = 29 :=
  six (P := fun v => reading 29 v = 29)
    row29_0 row29_1 row29_2 row29_3 row29_4 row29_5 u

theorem row30_0 : reading 30 0 = 30 := rfl
theorem row30_1 : reading 30 1 = 30 := rfl
theorem row30_2 : reading 30 2 = 30 := rfl
theorem row30_3 : reading 30 3 = 30 := rfl
theorem row30_4 : reading 30 4 = 30 := rfl
theorem row30_5 : reading 30 5 = 30 := rfl

theorem row30 (u : Fin 6) : reading 30 u = 30 :=
  six (P := fun v => reading 30 v = 30)
    row30_0 row30_1 row30_2 row30_3 row30_4 row30_5 u

theorem row31_0 : reading 31 0 = 31 := rfl
theorem row31_1 : reading 31 1 = 31 := rfl
theorem row31_2 : reading 31 2 = 31 := rfl
theorem row31_3 : reading 31 3 = 31 := rfl
theorem row31_4 : reading 31 4 = 31 := rfl
theorem row31_5 : reading 31 5 = 31 := rfl

theorem row31 (u : Fin 6) : reading 31 u = 31 :=
  six (P := fun v => reading 31 v = 31)
    row31_0 row31_1 row31_2 row31_3 row31_4 row31_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
