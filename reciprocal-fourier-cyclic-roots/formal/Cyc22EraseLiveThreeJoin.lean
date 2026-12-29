module

import Cyc22EraseLiveOne
public import Cyc22EraseLiveThreeAll
public import Cyc22EraseLiveNarrow

public section

/- An exact original-root test. The only open family in this cut has
   true smaller width four and opposite width five. No incidence count
   or stationarity negative is a substitute for that family. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveBridge
open scoped BigOperators Classical

attribute [local irreducible] rankTen roster

variable {q : ℂ} {A V : Finset G}

theorem after_three (hq : IsPrimitiveRoot q 22)
    (four : ∀ A V, Narrow q A V → Split.width V = 4 → Test q A V) :
    Transversality q :=
  from_widths hq (no_singleton hq) (LiveTwo.tested hq)
    (fun _ _ n small => LiveThree.Order.test_three hq n small) four

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveBridge
end
