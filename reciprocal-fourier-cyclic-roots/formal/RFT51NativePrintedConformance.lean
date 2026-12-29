module

import RFT51FullFromSameQPayments
public import RFT51NativePrintedStatements

import RFT51FullFromHistoricalEndpointPayments
import Cyc22PhysicalCoverage

public section

namespace RF.CyclicRootRoles.T51

open NativeSignedReceiver (sourceRoot printed_full_of_same_q_payments)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.NativeSignedReceiver
  (signed_from_native_endpoints)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SupportReadback
  (coverage)

/-- The actual original printed theorem. The two same-root numerical
sources are independent: signed native payments and live-roster coverage.
Its current transitive source closure and checker acceptance are separate. -/
theorem native_full_cyclic_conformance : PrintedFull := by
  exact printed_full_of_same_q_payments (signed_from_native_endpoints sourceRoot)
    (coverage sourceRoot)

end RF.CyclicRootRoles.T51
