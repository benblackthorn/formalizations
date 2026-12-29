module

public import RFT21CapCoordinateInterface
public import Mathlib.Basic.Complex.Basic

public section

noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Unit vector at the selected index. -/
@[expose] def spike (i : ι) : ι → ℂ := Cap.pulse ι i

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
