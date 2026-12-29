module

public import Cyc22DigitsLabelCentralFlatQuadSevenUnshifted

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

/-- Phase-adjusted sum of contributions through degree 4. -/
abbrev withPhase4 (L M : Triple) (u : Tapes) :=
  fee L M (u 0) 4 + fee L M (u 1) 3 + fee L M (u 2) 2 + fee L M (u 3) 1 + fee L M (u 4) 0

theorem full4 (g : Sheet) (L M : Triple) :
    moment L M 1 g.d g.j 4 = withPhase4 L M (recorded g) := by
  rw [at_one,open_sum4]
  change
    installment g L M 0 4 + installment g L M 1 3 + installment g L M 2 2 +
      installment g L M 3 1 + installment g L M 4 0 = _
  rw [charged4,charged3,charged2,charged1,charged0]; rfl

/-- Phase-adjusted sum of contributions through degree 5. -/
abbrev withPhase5 (L M : Triple) (u : Tapes) :=
  fee L M (u 0) 5 + fee L M (u 1) 4 + fee L M (u 2) 3 + fee L M (u 3) 2 + fee L M (u 4) 1 +
    fee L M (u 5) 0

theorem full5 (g : Sheet) (L M : Triple) :
    moment L M 1 g.d g.j 5 = withPhase5 L M (recorded g) := by
  rw [at_one,open_sum5]
  change
    installment g L M 0 5 + installment g L M 1 4 + installment g L M 2 3 +
      installment g L M 3 2 + installment g L M 4 1 + installment g L M 5 0 = _
  rw [charged5,charged4,charged3,charged2,charged1,charged0]; rfl

/-- Phase-adjusted sum of contributions through degree 6. -/
abbrev withPhase6 (L M : Triple) (u : Tapes) :=
  fee L M (u 0) 6 + fee L M (u 1) 5 + fee L M (u 2) 4 + fee L M (u 3) 3 + fee L M (u 4) 2 +
    fee L M (u 5) 1 + fee L M (u 6) 0

theorem full6 (g : Sheet) (L M : Triple) :
    moment L M 1 g.d g.j 6 = withPhase6 L M (recorded g) := by
  rw [at_one,open_sum6]
  change
    installment g L M 0 6 + installment g L M 1 5 + installment g L M 2 4 +
      installment g L M 3 3 + installment g L M 4 2 + installment g L M 5 1 +
      installment g L M 6 0 = _
  rw [charged6,charged5,charged4,charged3,charged2,charged1,charged0]; rfl

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
