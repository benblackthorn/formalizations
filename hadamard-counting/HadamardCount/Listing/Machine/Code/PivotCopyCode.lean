/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Code.Addresses

/-!
# Copy of the pivot Gram matrix

The copy reads the entries at the pivot rows and columns of the input.
-/

public section

namespace HadamardCount.Listing.Machine.Code.PivotCopy

open Reg

/-- Jump label starting the copy of one row of the pivot Gram submatrix. -/
abbrev copyNextRow (base : ℕ) : ℕ := base + 3
/-- Jump label copying one entry of the pivot Gram submatrix into memory. -/
abbrev copyCell (base : ℕ) : ℕ := base + 6
/-- Jump label jumping to the pivot second setup after copying the pivot Gram matrix. -/
abbrev done (base : ℕ) : ℕ := base + 14

/-- Copy the pivot Gram matrix and enter the second setup. -/
@[expose] def code (base pivotSetup : ℕ) : Program :=
  [
    .assign copyRow (lit 0),
    .assign copyAddress (lit pivotGramBase),
    .jumpIf .eq (reg rank) (lit 0) (done base),
    /- copyNextRow -/
    .load copyRowIndex (offsets 0 pivotRowsBase copyRow),
    .compute .mul copyRowOffset (reg copyRowIndex) (inp 0),
    .assign copyColumn (lit 0),
    /- copyCell -/
    .load copyColumnIndex (offsets 0 pivotRowsBase copyColumn),
    .loadInput copyEntry (offsets 4 copyRowOffset copyColumnIndex),
    .store (offset 0 copyAddress) (reg copyEntry),
    .compute .add copyAddress (reg copyAddress) (lit 1),
    .compute .add copyColumn (reg copyColumn) (lit 1),
    .jumpIf .lt (reg copyColumn) (reg rank) (copyCell base),
    .compute .add copyRow (reg copyRow) (lit 1),
    .jumpIf .lt (reg copyRow) (reg rank) (copyNextRow base),
    /- done -/
    .jump pivotSetup
  ]

end HadamardCount.Listing.Machine.Code.PivotCopy
