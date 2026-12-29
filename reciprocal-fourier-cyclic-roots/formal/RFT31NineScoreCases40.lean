module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row40_0 : reading 40 0 = 40 := rfl
theorem row40_1 : reading 40 1 = 40 := rfl
theorem row40_2 : reading 40 2 = 40 := rfl
theorem row40_3 : reading 40 3 = 40 := rfl
theorem row40_4 : reading 40 4 = 40 := rfl
theorem row40_5 : reading 40 5 = 40 := rfl

theorem row40 (u : Fin 6) : reading 40 u = 40 :=
  six (P := fun v => reading 40 v = 40)
    row40_0 row40_1 row40_2 row40_3 row40_4 row40_5 u

theorem row41_0 : reading 41 0 = 41 := rfl
theorem row41_1 : reading 41 1 = 41 := rfl
theorem row41_2 : reading 41 2 = 41 := rfl
theorem row41_3 : reading 41 3 = 41 := rfl
theorem row41_4 : reading 41 4 = 41 := rfl
theorem row41_5 : reading 41 5 = 41 := rfl

theorem row41 (u : Fin 6) : reading 41 u = 41 :=
  six (P := fun v => reading 41 v = 41)
    row41_0 row41_1 row41_2 row41_3 row41_4 row41_5 u

theorem row42_0 : reading 42 0 = 42 := rfl
theorem row42_1 : reading 42 1 = 42 := rfl
theorem row42_2 : reading 42 2 = 42 := rfl
theorem row42_3 : reading 42 3 = 42 := rfl
theorem row42_4 : reading 42 4 = 42 := rfl
theorem row42_5 : reading 42 5 = 42 := rfl

theorem row42 (u : Fin 6) : reading 42 u = 42 :=
  six (P := fun v => reading 42 v = 42)
    row42_0 row42_1 row42_2 row42_3 row42_4 row42_5 u

theorem row43_0 : reading 43 0 = 43 := rfl
theorem row43_1 : reading 43 1 = 43 := rfl
theorem row43_2 : reading 43 2 = 43 := rfl
theorem row43_3 : reading 43 3 = 43 := rfl
theorem row43_4 : reading 43 4 = 43 := rfl
theorem row43_5 : reading 43 5 = 43 := rfl

theorem row43 (u : Fin 6) : reading 43 u = 43 :=
  six (P := fun v => reading 43 v = 43)
    row43_0 row43_1 row43_2 row43_3 row43_4 row43_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
