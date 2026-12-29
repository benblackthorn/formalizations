module

public import Mathlib.Algebra.MvPolynomial.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion

/-- Polynomial ring on the primal and dual copies of the index set. -/
abbrev Raw (ι : Type) (B : Type*) [CommRing B] := MvPolynomial (ι ⊕ ι) B

end Deletion
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
