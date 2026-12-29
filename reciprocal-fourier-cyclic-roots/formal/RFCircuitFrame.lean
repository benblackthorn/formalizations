module

public import RFCircuitScaled

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E]

/-- A deconing and a radial normalization at any one original label. -/
structure Frame (D : Circuit I E) where
  /-- Incident vector at the centre of the frame. -/
  u : E
  u_ne : u ≠ 0
  point : D.common u
  /-- Marked circuit label fixing the direction scale. -/
  a : I
  anchor : a ∈ D.R
  /-- Gauge functional of the boundary frame. -/
  α : Module.Dual ℂ E
  unit : α u = 1
  /-- Distinguished direction through the incident vector. -/
  v : E
  solved : D.solves v
  gauge : α v = 0

variable (D : Circuit I E)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit
