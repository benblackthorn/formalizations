module

public import Cyc22BandEight64NoHoleIntegralBank
public import Cyc22BandEight64NoHoleRowTransport

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Bit, row centre, signed-section row step, even column centre,
actual gap of the two column sums. No gauge remains on the 23 joint
addresses. In particular the column shape and row set are dependent. -/
abbrev LiftParameters :=
  Fin 2 × K × ↥sectionSteps × K × ↥((Finset.univ : Finset K).erase 0)

theorem lifts_count : Fintype.card LiftParameters = 12100 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
    show Fintype.card K = 11 by simp [K,ZMod.card],show sectionSteps.card = 5 by decide]

namespace UnequalWord

end UnequalWord

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
