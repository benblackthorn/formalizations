module

public import Cyc22BandEight54RowsData

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
  renaming longTable → rowTable

/-- Row table values grouped into blocks of eleven for the five-site part. -/
@[expose] def longValues (r : Fin 462) : Fin 5 → ℕ :=
  rowTable ⟨r.val/11,by omega⟩ ⟨r.val%11,by omega⟩

/-- Seven exponents assembled from five long and two short entries. -/
@[expose] def rowExponents (r : Fin 462) : Fin 7 → ℕ :=
  fun i => Fin.addCases (m := 5) (n := 2) (longValues r) (![1,10] : Fin 2 → ℕ) i

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
