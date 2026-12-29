module

public import Cyc22DigitsLabelCentralFlatJetSignTree

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

theorem treeSecond3 : signTree [4,5,6,7,8,9,10] 2 (insert 2 ∅) = true :=
  fork (fork (by decide) (by decide)) (fork (by decide) (by decide))

theorem treeSecond4 : signTree [4,5,6,7,8,9,10] 3 (insert 2 ∅) = true :=
  fork (fork (by decide) (by decide)) (fork (by decide) (by decide))

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
