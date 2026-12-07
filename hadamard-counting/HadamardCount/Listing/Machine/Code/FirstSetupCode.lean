/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Code.Addresses

/-!
# First setup

The first setup reads the Gram matrix, clips the entry bound and tests the diagonal.
-/

public section

namespace HadamardCount.Listing.Machine.Code.FirstSetup

open Reg

/-- Jump label starting the inner entry scan for a row of the input Gram matrix. -/
abbrev scanRow (base : ℕ) : ℕ := base + 6
/-- Jump label loading an input Gram entry and taking its absolute value. -/
abbrev scanEntry (base : ℕ) : ℕ := base + 7
/-- Jump label updating `maximumEntry` with the current entry's magnitude. -/
abbrev entryMagnitude (base : ℕ) : ℕ := base + 10
/-- Jump label advancing to the next column or row in the input Gram scan. -/
abbrev nextEntry (base : ℕ) : ℕ := base + 12
/-- Jump label reading a diagonal Gram entry and testing whether it is negative. -/
abbrev scanDiagonal (base : ℕ) : ℕ := base + 20
/-- Jump label updating `maxDiagonal` with the current diagonal entry. -/
abbrev checkMaxDiagonal (base : ℕ) : ℕ := base + 23
/-- Jump label advancing to the next diagonal entry of the input Gram matrix. -/
abbrev nextDiagonal (base : ℕ) : ℕ := base + 25
/-- Jump label comparing the optional input entry bound with `maxDiagonal`. -/
abbrev clipBound (base : ℕ) : ℕ := base + 28
/-- Jump label applying the input entry bound when it is smaller than `maxDiagonal`. -/
abbrev useBound (base : ℕ) : ℕ := base + 31
/-- Jump label falling back to `maxDiagonal` when no finite input bound is given. -/
abbrev infiniteBound (base : ℕ) : ℕ := base + 34
/-- Jump label capping `entryLimit` at `1` for binary or ternary alphabets. -/
abbrev clipAlphabet (base : ℕ) : ℕ := base + 35
/-- Jump label branching to halt on a negative diagonal or to elimination otherwise. -/
abbrev checkDiagonal (base : ℕ) : ℕ := base + 38
/-- Jump label of the early halt instruction when a diagonal entry is negative. -/
abbrev halt (base : ℕ) : ℕ := base + 40

/-- The first setup, with a jump to elimination when the diagonal is nonnegative. -/
@[expose] def code (base elimination : ℕ) : Program :=
  [
    .assign maximumEntry (lit 0),
    .assign maxDiagonal (lit 0),
    .assign nonnegative (lit 1),
    .jumpIf .eq (inp 0) (lit 0) (clipBound base),
    .assign row (lit 0),
    .assign rowAddress (lit 4),
    /- scanRow -/
    .assign column (lit 0),
    /- scanEntry -/
    .loadInput entry (offsets 0 rowAddress column),
    .jumpIf .ge (reg entry) (lit 0) (entryMagnitude base),
    .compute .sub entry (lit 0) (reg entry),
    /- entryMagnitude -/
    .jumpIf .le (reg entry) (reg maximumEntry) (nextEntry base),
    .assign maximumEntry (reg entry),
    /- nextEntry -/
    .compute .add column (reg column) (lit 1),
    .jumpIf .lt (reg column) (inp 0) (scanEntry base),
    .compute .add rowAddress (reg rowAddress) (inp 0),
    .compute .add row (reg row) (lit 1),
    .jumpIf .lt (reg row) (inp 0) (scanRow base),
    .assign row (lit 0),
    .assign diagonalAddress (lit 4),
    .compute .add diagonalStride (inp 0) (lit 1),
    /- scanDiagonal -/
    .loadInput entry (offset 0 diagonalAddress),
    .jumpIf .ge (reg entry) (lit 0) (checkMaxDiagonal base),
    .assign nonnegative (lit 0),
    /- checkMaxDiagonal -/
    .jumpIf .le (reg entry) (reg maxDiagonal) (nextDiagonal base),
    .assign maxDiagonal (reg entry),
    /- nextDiagonal -/
    .compute .add diagonalAddress (reg diagonalAddress) (reg diagonalStride),
    .compute .add row (reg row) (lit 1),
    .jumpIf .lt (reg row) (inp 0) (scanDiagonal base),
    /- clipBound -/
    .jumpIf .lt (inp 3) (reg maxDiagonal) (useBound base),
    .assign entryLimit (reg maxDiagonal),
    .jump (clipAlphabet base),
    /- useBound -/
    .jumpIf .lt (inp 3) (lit 0) (infiniteBound base),
    .assign entryLimit (inp 3),
    .jump (clipAlphabet base),
    /- infiniteBound -/
    .assign entryLimit (reg maxDiagonal),
    /- clipAlphabet -/
    .jumpIf .eq (inp 2) (lit 2) (checkDiagonal base),
    .jumpIf .le (reg entryLimit) (lit 1) (checkDiagonal base),
    .assign entryLimit (lit 1),
    /- checkDiagonal -/
    .jumpIf .eq (reg nonnegative) (lit 0) (halt base),
    .jump elimination,
    /- halt -/
    .halt
  ]

end HadamardCount.Listing.Machine.Code.FirstSetup
