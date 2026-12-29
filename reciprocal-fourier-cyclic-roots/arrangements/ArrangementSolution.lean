module

public import ArrangementDefinitions
import RFT21NativeFaceConformance
import RFT41OrdinaryConformance

public section

namespace ReciprocalArrangements
open Module

/-- Theorem 2.1. Ideal rows form finitely many phase classes, and reciprocal
solutions form finitely many scalar classes. At group size above one, the ideal
length equals the beta invariant. Prime cyclic groups attain the binomial bound.
The negative correlation −r requires r > 0 and (n−1)r ≤ n. Equality gives
zero principal power. -/
theorem finiteFourierProfiles (G : Type) [AddCommGroup G] [Fintype G]
    [d : DecidableEq (AddChar G ℂ)] : Physical.Displayed.claim G :=
  open Legendre.Kary.Signed.Laurent.FourierNewton in
  LabelledCircuit.Physical.Displayed.Native.full_face_conforms G

/-- Theorem 4.1. Take a finite spanning family of nonzero complex linear
forms with distinct kernels and nonzero weights of total zero. Suppose every
nonempty proper balanced connected flat is a corank-one circuit with nonzero
normal term. The critical length equals the signed ordinary Euler characteristic
of the projective complement minus the number of these labelled flats. -/
theorem circuitLength {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] (L : I → Dual ℂ E) (w : I → ℂ) :
    Display41.Ordinary.ordinaryClaim L w :=
  open Legendre.Kary.Signed.Laurent.FourierNewton in
  LabelledCircuit.Display41.Ordinary.ordinary_conformance L w

end ReciprocalArrangements
