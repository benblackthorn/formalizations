module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row36_0 : reading 36 0 = 36 := rfl
theorem row36_1 : reading 36 1 = 36 := rfl
theorem row36_2 : reading 36 2 = 36 := rfl
theorem row36_3 : reading 36 3 = 36 := rfl
theorem row36_4 : reading 36 4 = 36 := rfl
theorem row36_5 : reading 36 5 = 36 := rfl

theorem row36 (u : Fin 6) : reading 36 u = 36 :=
  six (P := fun v => reading 36 v = 36)
    row36_0 row36_1 row36_2 row36_3 row36_4 row36_5 u

theorem row37_0 : reading 37 0 = 37 := rfl
theorem row37_1 : reading 37 1 = 37 := rfl
theorem row37_2 : reading 37 2 = 37 := rfl
theorem row37_3 : reading 37 3 = 37 := rfl
theorem row37_4 : reading 37 4 = 37 := rfl
theorem row37_5 : reading 37 5 = 37 := rfl

theorem row37 (u : Fin 6) : reading 37 u = 37 :=
  six (P := fun v => reading 37 v = 37)
    row37_0 row37_1 row37_2 row37_3 row37_4 row37_5 u

theorem row38_0 : reading 38 0 = 38 := rfl
theorem row38_1 : reading 38 1 = 38 := rfl
theorem row38_2 : reading 38 2 = 38 := rfl
theorem row38_3 : reading 38 3 = 38 := rfl
theorem row38_4 : reading 38 4 = 38 := rfl
theorem row38_5 : reading 38 5 = 38 := rfl

theorem row38 (u : Fin 6) : reading 38 u = 38 :=
  six (P := fun v => reading 38 v = 38)
    row38_0 row38_1 row38_2 row38_3 row38_4 row38_5 u

theorem row39_0 : reading 39 0 = 39 := rfl
theorem row39_1 : reading 39 1 = 39 := rfl
theorem row39_2 : reading 39 2 = 39 := rfl
theorem row39_3 : reading 39 3 = 39 := rfl
theorem row39_4 : reading 39 4 = 39 := rfl
theorem row39_5 : reading 39 5 = 39 := rfl

theorem row39 (u : Fin 6) : reading 39 u = 39 :=
  six (P := fun v => reading 39 v = 39)
    row39_0 row39_1 row39_2 row39_3 row39_4 row39_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
