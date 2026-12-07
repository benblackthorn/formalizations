/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Counting.SingleScale.SquareCount
import HadamardCount.Counting.Applications.DesignObjects
public import HadamardCount.Counting.Applications.Conference
import HadamardCount.Counting.Multiscale.SquareBound

/-!
# The counts of conference matrices and point-labelled symmetric designs

The bounds of Section 3.3 on conference matrices and on point-labelled symmetric
designs, from the bound on square sign realizations of `SquareBound`.
-/

public section

namespace HadamardCount.Counting

/-- The bound on square sign realizations: `log max(1, count) ≤ C n² / log(3n)` for every `G`
of order `n ≥ 1`. -/
theorem square_sign_realization_bound : SquareSignRealizationBound :=
  square_sign_realization_bound_of_count HadamardCount.square_sign_realization_count_le

/-- The bound of Section 3.3 on conference matrices: `log max(1, count) ≤ C n² / log(3n)` for
every `n ≥ 1`, with an absolute constant `C`. -/
theorem conference_matrix_count_bound : ConferenceMatrixCountBound :=
  conference_matrix_count_of_square square_sign_realization_bound

/-- The bound of Section 3.3 on point-labelled symmetric designs:
`log₂ max(1, count) ≤ C v² / log v` for every `v ≥ 2`, with an absolute constant `C`. -/
theorem symmetric_design_count_bound : SymmetricDesignCountBound :=
  symmetric_design_count_of_square square_sign_realization_bound

end HadamardCount.Counting
