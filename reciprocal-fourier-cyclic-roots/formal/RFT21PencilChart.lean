module

public import RFT21PencilEuler

public section

/- A family of explicit substitutions in every commutative complex
   algebra. Mark slots are ordered as all time then all characters.
   The inverse parameter is left explicit over the base ring. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Pencil
open scoped Classical

variable (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Normalized graph equations for the labelled products. -/
@[expose] def GraphRows (w : Label G → R) (x z : G → R) : Prop :=
  x 0 = 1 ∧ ∀ l, forms G x l * against G z l = w l

variable {w r : Label G → R}

end Pencil
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
