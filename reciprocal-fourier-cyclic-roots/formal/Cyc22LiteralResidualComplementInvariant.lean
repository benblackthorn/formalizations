module

public import Cyc22OrbitPhysicalTerminal

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Pointwise invariance on the two literal complementary residual shores. -/
theorem c22LiteralResidualSignedDeficit_compl (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) :
    c22LiteralResidualSignedDeficit q (Uᶜ, Vᶜ) = c22LiteralResidualSignedDeficit q (U, V) :=
  (c22LiteralResidualSignedDeficit_swap q Uᶜ Vᶜ).trans
    (c22LiteralResidualSignedDeficit_complementSwap q U V).symm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
