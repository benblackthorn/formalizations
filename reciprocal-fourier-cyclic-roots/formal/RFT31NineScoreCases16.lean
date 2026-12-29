module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row16_0 : reading 16 0 = 16 := rfl
theorem row16_1 : reading 16 1 = 16 := rfl
theorem row16_2 : reading 16 2 = 16 := rfl
theorem row16_3 : reading 16 3 = 16 := rfl
theorem row16_4 : reading 16 4 = 16 := rfl
theorem row16_5 : reading 16 5 = 16 := rfl

theorem row16 (u : Fin 6) : reading 16 u = 16 :=
  six (P := fun v => reading 16 v = 16)
    row16_0 row16_1 row16_2 row16_3 row16_4 row16_5 u

theorem row17_0 : reading 17 0 = 17 := rfl
theorem row17_1 : reading 17 1 = 17 := rfl
theorem row17_2 : reading 17 2 = 17 := rfl
theorem row17_3 : reading 17 3 = 17 := rfl
theorem row17_4 : reading 17 4 = 17 := rfl
theorem row17_5 : reading 17 5 = 17 := rfl

theorem row17 (u : Fin 6) : reading 17 u = 17 :=
  six (P := fun v => reading 17 v = 17)
    row17_0 row17_1 row17_2 row17_3 row17_4 row17_5 u

theorem row18_0 : reading 18 0 = 18 := rfl
theorem row18_1 : reading 18 1 = 18 := rfl
theorem row18_2 : reading 18 2 = 18 := rfl
theorem row18_3 : reading 18 3 = 18 := rfl
theorem row18_4 : reading 18 4 = 18 := rfl
theorem row18_5 : reading 18 5 = 18 := rfl

theorem row18 (u : Fin 6) : reading 18 u = 18 :=
  six (P := fun v => reading 18 v = 18)
    row18_0 row18_1 row18_2 row18_3 row18_4 row18_5 u

theorem row19_0 : reading 19 0 = 19 := rfl
theorem row19_1 : reading 19 1 = 19 := rfl
theorem row19_2 : reading 19 2 = 19 := rfl
theorem row19_3 : reading 19 3 = 19 := rfl
theorem row19_4 : reading 19 4 = 19 := rfl
theorem row19_5 : reading 19 5 = 19 := rfl

theorem row19 (u : Fin 6) : reading 19 u = 19 :=
  six (P := fun v => reading 19 v = 19)
    row19_0 row19_1 row19_2 row19_3 row19_4 row19_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
