module

public import Cyc22DigitsLabelCentralFlatQuadSevenShifted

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

/-- Vanishing of the prescribed unshifted coefficients of a block. -/
abbrev Stays (u : Block) (L M : Triple) :=
  fee L M u 2 = 0 ∧ fee L M u 3 = 0 ∧ fee L M u 4 = 0 ∧ fee L M u 5 = 0 ∧ fee L M u 6 = 0

/-- Vanishing of the prescribed phase-adjusted coefficients across levels. -/
abbrev Moves (u : Tapes) (L M : Triple) :=
  withPhase2 L M u = 0 ∧ withPhase3 L M u = 0 ∧ withPhase4 L M u = 0 ∧
    withPhase5 L M u = 0 ∧ withPhase6 L M u = 0

theorem still_pass (g : Sheet) (L M : Triple) (p : Permit g L M 0) :
    Stays (recorded g 0) L M := by
  have h := p.2.2.2
  exact ⟨(bare2 g L M).symm.trans (h 2),
    (bare3 g L M).symm.trans (h 3),
    (bare4 g L M).symm.trans (h 4),
    (bare5 g L M).symm.trans (h 5),
    (bare6 g L M).symm.trans (h 6)⟩

theorem shifted_pass (g : Sheet) (L M : Triple) (p : Permit g L M 1) :
    Moves (recorded g) L M := by
  have h := p.2.2.2
  exact ⟨(full2 g L M).symm.trans (h 2),
    (full3 g L M).symm.trans (h 3),
    (full4 g L M).symm.trans (h 4),
    (full5 g L M).symm.trans (h 5),
    (full6 g L M).symm.trans (h 6)⟩

end Sixth

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
