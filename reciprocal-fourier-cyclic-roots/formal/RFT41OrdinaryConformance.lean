module

public import RFT41OrdinaryStatements
import RFT41OrdinaryPrinted

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
open Module
open scoped Classical

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (w : I → ℂ)

theorem ordinary_conformance : ordinaryClaim L w := by
  unfold ordinaryClaim
  intro he hd hf hw ht hc hn
  exact singular_circuit_loss L w he hd hf hw ht hc hn

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
