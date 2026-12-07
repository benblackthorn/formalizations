/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Applications
import HadamardCount.Counting.Applications.ApplicationHelpers
import HadamardCount.Counting.Multiscale

/-!
# The count of weighing matrices

The bound of Section 3.3 on weighing matrices, from the second bound of Theorem 3.1.
-/

public section

namespace HadamardCount.Counting

/-- The bound of Section 3.3 on weighing matrices: `log max(1, count) ≤ C n² / log(3n)` for
every `n ≥ 1` and every weight `k`, with an absolute constant `C`. -/
theorem weighing_matrix_count_bound : WeighingMatrixCountBound := by
  obtain ⟨C,hC,H⟩ := weighing_and_conference_of_perRow multiscale_per_row_bound
  exact ⟨C,hC,fun n hn => (H n hn).1⟩

end HadamardCount.Counting
