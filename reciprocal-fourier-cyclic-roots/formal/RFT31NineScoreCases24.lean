module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row24_0 : reading 24 0 = 24 := rfl
theorem row24_1 : reading 24 1 = 24 := rfl
theorem row24_2 : reading 24 2 = 24 := rfl
theorem row24_3 : reading 24 3 = 24 := rfl
theorem row24_4 : reading 24 4 = 24 := rfl
theorem row24_5 : reading 24 5 = 24 := rfl

theorem row24 (u : Fin 6) : reading 24 u = 24 :=
  six (P := fun v => reading 24 v = 24)
    row24_0 row24_1 row24_2 row24_3 row24_4 row24_5 u

theorem row25_0 : reading 25 0 = 25 := rfl
theorem row25_1 : reading 25 1 = 25 := rfl
theorem row25_2 : reading 25 2 = 25 := rfl
theorem row25_3 : reading 25 3 = 25 := rfl
theorem row25_4 : reading 25 4 = 25 := rfl
theorem row25_5 : reading 25 5 = 25 := rfl

theorem row25 (u : Fin 6) : reading 25 u = 25 :=
  six (P := fun v => reading 25 v = 25)
    row25_0 row25_1 row25_2 row25_3 row25_4 row25_5 u

theorem row26_0 : reading 26 0 = 26 := rfl
theorem row26_1 : reading 26 1 = 26 := rfl
theorem row26_2 : reading 26 2 = 26 := rfl
theorem row26_3 : reading 26 3 = 26 := rfl
theorem row26_4 : reading 26 4 = 26 := rfl
theorem row26_5 : reading 26 5 = 26 := rfl

theorem row26 (u : Fin 6) : reading 26 u = 26 :=
  six (P := fun v => reading 26 v = 26)
    row26_0 row26_1 row26_2 row26_3 row26_4 row26_5 u

theorem row27_0 : reading 27 0 = 27 := rfl
theorem row27_1 : reading 27 1 = 27 := rfl
theorem row27_2 : reading 27 2 = 27 := rfl
theorem row27_3 : reading 27 3 = 27 := rfl
theorem row27_4 : reading 27 4 = 27 := rfl
theorem row27_5 : reading 27 5 = 27 := rfl

theorem row27 (u : Fin 6) : reading 27 u = 27 :=
  six (P := fun v => reading 27 v = 27)
    row27_0 row27_1 row27_2 row27_3 row27_4 row27_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
