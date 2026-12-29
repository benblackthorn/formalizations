module

public import RFT41FaceStatement
import RFT41FaceBinding
import RFT41DirectReceiver

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41

open Module

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- Labelled circuit loss, including multiplicities, on every decone. -/
theorem labelled_circuit_loss (L : I → Dual ℂ E) (w : I → ℂ) : claim L w :=
  (statement_same L w).mp (ProductPencil.boundary_circuit_loss_direct L w)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41
