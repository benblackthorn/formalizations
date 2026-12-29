module

public import Cyc22PaleySevenFourUnique
public import Cyc22PaleySevenFourConverse

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence renaming FourRow → Tag

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

theorem majority_four_count (q : C22ProjectiveRoot) :
    ((positiveSites q 7 8).filter fun p => majority p.1 = 4).card = 12100 :=
  count_of_relations (necessity q) (synthesis q)

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
