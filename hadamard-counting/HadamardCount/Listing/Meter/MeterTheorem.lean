/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.Spec
public import HadamardCount.Counting.Multiscale
public import HadamardCount.Counting.SingleScale

/-!
# The listing program meets its specification

`program_spec` proves `ProgramSpec` for the listing program of Theorem 5.1 from the
per-row bound of Theorem 3.1 for `t × n` integer matrices and the trace-cap bound of
Theorem 3.3.
-/

public section

namespace HadamardCount.Listing

/-- The listing program of Theorem 5.1 meets `ProgramSpec`: the bounds of `ProgramBounds`
and the facts about its pivot plan and its row scan. -/
theorem program_spec : ProgramSpec :=
  programSpec_of_counts Counting.multiscale_per_row_bound Counting.single_scale_trace_cap_bound

end HadamardCount.Listing
