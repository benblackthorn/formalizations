module

public import Cyc22LengthTerms
public import Cyc22EraseLiveBillRoles
import RFT41C14LiteralRoot
import Cyc22EraseSegreLengthFromPayments

public section

namespace Cyc22.LengthInterface

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread.Compare
  (length22_of_payments)

/-- Both labelled product-one lengths, with the two numerical inputs
    at a single primitive root of order 22.  Neither quotient is replaced
    by a radical quotient or by its set of complex points. -/
theorem printed_lengths_of_payments {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (gross : SignedLedger q) (loss : Coverage q) :
    RF.CyclicRootRoles.PrintedLengths :=
  ⟨RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks.order14_product_one,
    length22_of_payments hq gross loss⟩

end Cyc22.LengthInterface
