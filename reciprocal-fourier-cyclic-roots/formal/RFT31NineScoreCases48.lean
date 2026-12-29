module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row48_0 : reading 48 0 = 48 := rfl
theorem row48_1 : reading 48 1 = 48 := rfl
theorem row48_2 : reading 48 2 = 48 := rfl
theorem row48_3 : reading 48 3 = 48 := rfl
theorem row48_4 : reading 48 4 = 48 := rfl
theorem row48_5 : reading 48 5 = 48 := rfl

theorem row48 (u : Fin 6) : reading 48 u = 48 :=
  six (P := fun v => reading 48 v = 48)
    row48_0 row48_1 row48_2 row48_3 row48_4 row48_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
