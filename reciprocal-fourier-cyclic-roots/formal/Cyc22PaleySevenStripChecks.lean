module

public import Cyc22PaleySevenStrip

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

/-- Holes 0,1,2. The surviving extra site is 3, not 2. -/
theorem frame_two : ∀ a b c d e : Bool, let s := bits a b c d e;
    IsSign s.ten → IsSign s.three → BasicStrip s ∨ s = strip (tone 2) := by
  decide

/-- Holes 0,1,3. Check at 2, and allow centre 3. -/
theorem frame_three : ∀ a b c d e : Bool, let s := bits a b c d e;
    IsSign s.ten → IsSign s.two → BasicStrip s ∨ s = strip (tone 3) := by
  decide

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
