/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Applications
import HadamardCount.Counting.Applications.DesignIncidence
import HadamardCount.Counting.Multiscale

/-!
# The count of incidence matrices

The bound of Section 3.3 on the `v × v` incidence matrices, from the second bound of
Theorem 3.1.
-/

public section

namespace HadamardCount.Counting

/-- The bound of Section 3.3 on incidence matrices: `log₂ max(1, count) ≤ C v² / log v` for
every `v ≥ 2`, with an absolute constant `C`. -/
theorem incidence_matrix_count_bound : IncidenceMatrixCountBound :=
  incidence_matrix_count_of_perRow multiscale_per_row_bound

end HadamardCount.Counting
