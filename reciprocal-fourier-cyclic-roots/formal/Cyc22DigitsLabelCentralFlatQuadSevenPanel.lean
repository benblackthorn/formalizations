module

public import Cyc22DigitsLabelCentralFlatQuadSevenColumns

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Sixth

/-- Block of twenty-five field coefficients. -/
abbrev Block := Fin 25 → F

/-- Frequency coefficients, slots grouped by weights 0, 2, ... , 6.
The first quartet is on the doubles, the second on the holes.
Slots 4, 11, 12 and 24 include the second cubic reversal. -/
abbrev features (C D : Triple) : Block :=
  ![1,7*C.q,7*D.q,4*C.u,-4*D.u,3*C.q^2+3*C.e,3*C.q^2+4*C.e,3*D.q^2+3*D.e,3*D.q^2+4*D.e,
    49*C.q*D.q,9*C.q*C.u,-9*D.q*D.u,-28*C.q*D.u,28*C.u*D.q,2*C.q^3+7*C.q*C.e,
    9*C.u^2+5*C.q*C.e,7*C.q^3+5*C.u^2+6*C.q*C.e,2*D.q^3+7*D.q*D.e,9*D.u^2+5*D.q*D.e,
    7*D.q^3+5*D.u^2+6*D.q*D.e,7*C.q*(3*D.q^2+3*D.e),7*C.q*(3*D.q^2+4*D.e),
    7*D.q*(3*C.q^2+3*C.e),7*D.q*(3*C.q^2+4*C.e),-16*C.u*D.u]

/-- Read one homogeneous part in the row moments. -/
@[expose] def fee (L M : Triple) (v : Block) : ℕ → F
  | 0 => v 0
  | 1 => 0
  | 2 => L.q*v 1 + M.q*v 2
  | 3 => L.u*v 3 + M.u*v 4
  | 4 => L.q^2*v 5 + L.e*v 6 + M.q^2*v 7 + M.e*v 8 + L.q*M.q*v 9
  | 5 => L.q*L.u*v 10 + M.q*M.u*v 11 + L.q*M.u*v 12 + L.u*M.q*v 13
  | 6 => L.q^3*v 14 + L.u^2*v 15 + L.q*L.e*v 16 + M.q^3*v 17 + M.u^2*v 18 + M.q*M.e*v 19 +
      L.q*M.q^2*v 20 + L.q*M.e*v 21 + L.q^2*M.q*v 22 + L.e*M.q*v 23 + L.u*M.u*v 24
  | _ => 0

/-- Moment data of the second set difference enlarged by the auxiliary keys. -/
abbrev west (g : Sheet) (Z : Keys) := dataAt ((g.j \ g.d) ∪ Z)
/-- Moment data of the first set difference enlarged by the auxiliary keys. -/
abbrev east (g : Sheet) (Z : Keys) := dataAt ((g.d \ g.j) ∪ Z)

/-- Kernel weight times the phase coefficient at the negated auxiliary total. -/
abbrev expense (g : Sheet) (k : ℕ) (Z : Keys) :=
  kernel g.d g.j Z * phase (-Low.total Z) k

/-- Indexed sum of weighted contributions from the auxiliary subsets. -/
abbrev panel (g : Sheet) (k : ℕ) : Block := fun i =>
  ∑ Z ∈ extras g.d g.j, expense g k Z * features (west g Z) (east g Z) i

/-- Convolution of Schur terms with the second triple reversed. -/
abbrev mutualPart (L M C D : Triple) := times (schur L C) (schur M.reverse D)

/-- Sum of the mutual Schur contributions with their kernel and phase weights. -/
abbrev installment (g : Sheet) (L M : Triple) (k n : ℕ) : F :=
  ∑ Z ∈ extras g.d g.j, expense g k Z * mutualPart L M (west g Z) (east g Z) n

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
