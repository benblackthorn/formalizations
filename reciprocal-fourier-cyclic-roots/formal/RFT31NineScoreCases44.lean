module

public import RFT31NineClassifier
import RFT31NineSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

namespace Scores

theorem row44_0 : reading 44 0 = 44 := rfl
theorem row44_1 : reading 44 1 = 44 := rfl
theorem row44_2 : reading 44 2 = 44 := rfl
theorem row44_3 : reading 44 3 = 44 := rfl
theorem row44_4 : reading 44 4 = 44 := rfl
theorem row44_5 : reading 44 5 = 44 := rfl

theorem row44 (u : Fin 6) : reading 44 u = 44 :=
  six (P := fun v => reading 44 v = 44)
    row44_0 row44_1 row44_2 row44_3 row44_4 row44_5 u

theorem row45_0 : reading 45 0 = 45 := rfl
theorem row45_1 : reading 45 1 = 45 := rfl
theorem row45_2 : reading 45 2 = 45 := rfl
theorem row45_3 : reading 45 3 = 45 := rfl
theorem row45_4 : reading 45 4 = 45 := rfl
theorem row45_5 : reading 45 5 = 45 := rfl

theorem row45 (u : Fin 6) : reading 45 u = 45 :=
  six (P := fun v => reading 45 v = 45)
    row45_0 row45_1 row45_2 row45_3 row45_4 row45_5 u

theorem row46_0 : reading 46 0 = 46 := rfl
theorem row46_1 : reading 46 1 = 46 := rfl
theorem row46_2 : reading 46 2 = 46 := rfl
theorem row46_3 : reading 46 3 = 46 := rfl
theorem row46_4 : reading 46 4 = 46 := rfl
theorem row46_5 : reading 46 5 = 46 := rfl

theorem row46 (u : Fin 6) : reading 46 u = 46 :=
  six (P := fun v => reading 46 v = 46)
    row46_0 row46_1 row46_2 row46_3 row46_4 row46_5 u

theorem row47_0 : reading 47 0 = 47 := rfl
theorem row47_1 : reading 47 1 = 47 := rfl
theorem row47_2 : reading 47 2 = 47 := rfl
theorem row47_3 : reading 47 3 = 47 := rfl
theorem row47_4 : reading 47 4 = 47 := rfl
theorem row47_5 : reading 47 5 = 47 := rfl

theorem row47 (u : Fin 6) : reading 47 u = 47 :=
  six (P := fun v => reading 47 v = 47)
    row47_0 row47_1 row47_2 row47_3 row47_4 row47_5 u

end Scores

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
