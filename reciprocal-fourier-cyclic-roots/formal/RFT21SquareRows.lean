module

public import RFT21RecurrenceStepInterface
public import RFT21DeletionCentral

public section

/- Original variables: s, b, (x_g), (y_g). The row at the time
   origin is replaced by x₀−1, not the zero *character* row. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Readback.Square
open Pencil Deletion
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

export Deletion.Recurrence (Vars)

variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {B : Type} [CommRing B] [Algebra ℂ B]

end Readback.Square
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
