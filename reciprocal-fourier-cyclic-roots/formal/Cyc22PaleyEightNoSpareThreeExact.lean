module

public import Cyc22PaleyEightNoSpareThreeBoundBlocks
public import Cyc22BalancedLower
import Mathlib.Data.Finset.Card
public import Cyc22SevenResidualJoin

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.SevenOne

namespace ThreeMass

variable (q : C22ProjectiveRoot)

/-- The original seven-field record, after discharging its last two
entries and the lower half of the first counting entry. The two
distinct extension hypotheses are not a single aggregate weight. -/
theorem inputs (p₁ : ExtendSix q 1) (p₂ : ExtendSix q 2)
    (r : NoSixRepeated q) (v : NoSixTwo q) (u : (balancedOne q).card ≤ 24200) :
    EightNeeds q :=
  { oneParent := p₁
    twoParent := p₂
    noRepeated := r
    noTwo := v
    oneCount := le_antisymm u (Balanced.lower q)
    sevenCount := seven q
    threeCount := three q }

end ThreeMass

end C22Incidence.SevenOne

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
