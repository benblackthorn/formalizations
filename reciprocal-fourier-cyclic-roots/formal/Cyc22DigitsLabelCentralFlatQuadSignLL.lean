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

theorem flagLLLL : gateTree [5,6,7,8,9] 4 ∅ = true :=
  branch (branch (by decide) (by decide)) (branch (by decide) (by decide))

theorem flagLLLR : gateTree [5,6,7,8,9] 3 (insert 4 ∅) = true :=
  branch (branch (by decide) (by decide)) (branch (by decide) (by decide))

theorem flagLLRL : gateTree [5,6,7,8,9] 3 (insert 3 ∅) = true :=
  branch (branch (by decide) (by decide)) (branch (by decide) (by decide))

theorem flagLLRR : gateTree [5,6,7,8,9] 2 (insert 4 (insert 3 ∅)) = true :=
  branch (branch (by decide) (by decide)) (branch (by decide) (by decide))

theorem flagLL : gateTree [3,4,5,6,7,8,9] 4 ∅ = true :=
  branch (branch flagLLLL flagLLLR) (branch flagLLRL flagLLRR)

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
