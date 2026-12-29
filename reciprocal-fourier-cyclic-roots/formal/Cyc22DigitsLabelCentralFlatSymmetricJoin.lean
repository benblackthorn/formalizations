module

public import Cyc22DigitsLabelCentralFlatSymmetricSpots
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem symmetric_good : GoodSum symmetricFour := by
  have hf := charges_four (a := 2) (b := 5) (c := 7) (d := 10)
    (by decide) (by decide) (by decide)
  simp only [GoodSum,symmetricFour,hf]
  decide

theorem symmetric_regular : RegularRead symmetricFour :=
  fun _ _ h => h.read_clear symmetric_good (symmetric_size h)

theorem symmetric_joint {q : C22ProjectiveRoot} {b c : Bool} {N : Keys} {u v s t y z : F}
    (m : InBand u v N) (hst : s ≠ t) (hyz : y ≠ z)
    (hm : (pairedRow b {s,t} {y,z},markedColumn c u v N) ∈ sectorMasks q 1)
    (he : chart u v N = symmetricFour) :
    Joint q (pairedRow b {s,t} {y,z},markedColumn c u v N) := by
  apply regular_joint m hst hyz hm
  · rw [he]
    exact symmetric_regular
  · rw [he,symmetric_fixed]
    exact symmetric_regular

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
