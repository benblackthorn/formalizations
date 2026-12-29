module

public import Cyc22PaleyAdjacentInput
import Cyc22ReverseComponents
import Cyc22ReversePaleyCount
import Cyc22ReverseOverlapExit
import Cyc22TwelveInputAfter

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold

namespace Reverse

/-- The original reverse field at the same labelled root. -/
theorem actual_reverse (q : C22ProjectiveRoot) :
    ((other q).filter fun p => ¬ 6 < majority p.1).card = 36300 + 48400 :=
  reverse_of_components q
    (fun {U V} hp => Common.no_single (q:=q) (U:=U) (V:=V) hp)
    (Paley.eight_count q) (Paley.seven_count q)

end Reverse

/-- The original record, without an additional numerical or shape hypothesis. -/
theorem actual_input (q : C22ProjectiveRoot) : Input q :=
  input_after_twelve q (Reverse.actual_reverse q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold
