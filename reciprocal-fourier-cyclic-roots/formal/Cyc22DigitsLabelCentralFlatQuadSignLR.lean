module

public import Cyc22DigitsLabelCentralFlatQuadSignScope

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

theorem flagLRLL : gateTree [5,6,7,8,9] 3 (insert 2 ∅) = true :=
  branch (branch (by decide) (by decide)) (branch (by decide) (by decide))

theorem flagLRLR : gateTree [5,6,7,8,9] 2 (insert 4 (insert 2 ∅)) = true :=
  branch (branch (by decide) (by decide)) (branch (by decide) (by decide))

theorem flagLRRL : gateTree [5,6,7,8,9] 2 (insert 3 (insert 2 ∅)) = true :=
  branch (branch (by decide) (by decide)) (branch (by decide) (by decide))

theorem flagLRRR : gateTree [5,6,7,8,9] 1 (insert 4 (insert 3 (insert 2 ∅))) = true :=
  branch (branch (by decide) (by decide)) (by decide)

theorem flagLR : gateTree [3,4,5,6,7,8,9] 3 (insert 2 ∅) = true :=
  branch (branch flagLRLL flagLRLR) (branch flagLRRL flagLRRR)

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
