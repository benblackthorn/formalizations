module

public import RFT21NegativeAvoid

public section

/- Do not divide by the target at character zero. At equality,
   both branches are retained, and they need not be disjoint. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open BoundaryFibre
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Character table evaluated at the given group element. -/
abbrev forward (χ : AddChar G ℂ) (g : G) := χ g
/-- Character table evaluated at the additive inverse. -/
abbrev backward (χ : AddChar G ℂ) (g : G) := χ (-g)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
