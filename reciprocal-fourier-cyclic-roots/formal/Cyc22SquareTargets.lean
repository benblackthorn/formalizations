module

public import Cyc22SquareSlices

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- Comparison targets from the old independent ordered calculation,
not a proof or an oracle for any rank. The omitted entries are zero
and are equally subject to the moment check below. -/
@[expose] def expectedRaw (m n : ℕ) : ℤ :=
  match m,n with
  | 4, 4 => 48400
  | 6, 6 => 1456840
  | 6, 7 => 12100
  | 7, 7 => 1587520
  | 7, 8 => 79860
  | 8, 8 => 11301400
  | 7, 9 => 9680
  | 8, 9 => 229900
  | 9, 9 => 8712000
  | 7, 10 => 968
  | 8, 10 => 16940
  | 9, 10 => 450120
  | 10, 10 => 29040000
  | 9, 11 => 29040
  | 10, 11 => 759880
  | 11, 11 => 17985440
  | 9, 12 => 2420
  | 10, 12 => 62920
  | 11, 12 => 759880
  | 10, 13 => 2420
  | 11, 13 => 29040
  | _, _ => 0

/-- Expected signed contribution for the small-width case. -/
@[expose] def expectedSmall (m n : ℕ) : ℤ := (-1 : ℤ)^(m+n) * expectedRaw m n

/-- Expected contribution with large first width reduced by complementation and exchange. -/
@[expose] def expectedSorted (m n : ℕ) : ℤ :=
  if m ≤ 11 then expectedSmall m n else expectedSmall (22-n) (22-m)

/-- Expected contribution after ordering the two widths. -/
@[expose] def expected (m n : ℕ) : ℤ :=
  if m ≤ n then expectedSorted m n else expectedSorted n m

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
