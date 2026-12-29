module

public import Cyc22IntegralAdjacentOne
import Cyc22ActualPositiveTransformCRT

/-! Single-site CRT readback and the original ordered one-double count. -/

public section

open Legendre.Kary.Signed.Laurent.FourierNewton

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
namespace IntegralJet

open AdjFold AdjFold.EvenCenter

/-- Each coordinate is read at the original site, before taking any image or filter. -/
theorem literal_decoder : Decoder where
  residue := fun _ => rfl
  parity := fun _ => rfl

/-- The `one` field of `AdjFold.Input q`, with no instance of that structure assumed. -/
theorem one_double_count (q : C22ProjectiveRoot) :
    ((repeated q).filter fun p => doubles p.2 = 1).card = 12100 :=
  adjacent_one literal_decoder q

end IntegralJet
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
