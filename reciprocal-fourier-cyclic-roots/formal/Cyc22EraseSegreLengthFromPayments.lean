module

public import Cyc22EraseSegreLengthFromLedger
public import Cyc22EraseLiveThreeEntire

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare

open RF.CyclicRootRoles (Length22)

/-- The geometric term is supplied on every original live mask at the
    same primitive root. The two numerical statements remain explicit. -/
theorem length22_of_payments {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (gross : SignedLedger q) (loss : Coverage q) : Length22 495304294056 :=
  length22_of_ledger hq gross loss (LiveBridge.radial_all hq)

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
