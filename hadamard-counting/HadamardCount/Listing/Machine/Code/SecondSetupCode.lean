/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Code.Addresses

/-!
# Second setup

The second setup clips the entry bound for the Gram matrix of the search.
-/

public section

namespace HadamardCount.Listing.Machine.Code.SecondSetup

open Reg

/-- Jump label loading a diagonal entry of the search Gram matrix and updating the maximum. -/
abbrev scanDiagonal (base : ℕ) : ℕ := base + 6
/-- Jump label advancing to the next diagonal entry of the search Gram matrix. -/
abbrev nextDiagonal (base : ℕ) : ℕ := base + 9
/-- Jump label clipping `searchBound` to the minimum of `entryLimit` and `searchMaxDiagonal`. -/
abbrev clipBound (base : ℕ) : ℕ := base + 12
/-- Jump label setting `searchBound` to `entryLimit` when it is below `searchMaxDiagonal`. -/
abbrev useBound (base : ℕ) : ℕ := base + 15
/-- Jump label capping `searchBound` at `1` for binary or ternary alphabets. -/
abbrev clipAlphabet (base : ℕ) : ℕ := base + 16
/-- Jump label negating `searchBound` into `negSearchBound` and jumping to the search. -/
abbrev negateBound (base : ℕ) : ℕ := base + 19

/-- Set the search dimensions and bounds. The diagonal address starts at gramBase.
The instruction supplied by readDiagonal reads the Gram matrix from the input or from memory. -/
@[expose] def code (base search : ℕ) (rows : Operand) (gramBase : ℕ)
    (readDiagonal : ℕ → Address → Instruction) : Program :=
  [
    .assign searchMaxDiagonal (lit 0),
    .assign searchRows rows,
    .compute .add searchStride (reg searchRows) (lit 1),
    .jumpIf .eq (reg searchRows) (lit 0) (clipBound base),
    .assign diagonalIndex (lit 0),
    .assign searchDiagonalAddress (lit gramBase),
    /- scanDiagonal -/
    readDiagonal diagonalEntry (offset 0 searchDiagonalAddress),
    .jumpIf .le (reg diagonalEntry) (reg searchMaxDiagonal) (nextDiagonal base),
    .assign searchMaxDiagonal (reg diagonalEntry),
    /- nextDiagonal -/
    .compute .add searchDiagonalAddress (reg searchDiagonalAddress) (reg searchStride),
    .compute .add diagonalIndex (reg diagonalIndex) (lit 1),
    .jumpIf .lt (reg diagonalIndex) (reg searchRows) (scanDiagonal base),
    /- clipBound -/
    .jumpIf .lt (reg entryLimit) (reg searchMaxDiagonal) (useBound base),
    .assign searchBound (reg searchMaxDiagonal),
    .jump (clipAlphabet base),
    /- useBound -/
    .assign searchBound (reg entryLimit),
    /- clipAlphabet -/
    .jumpIf .eq (inp 2) (lit 2) (negateBound base),
    .jumpIf .le (reg searchBound) (lit 1) (negateBound base),
    .assign searchBound (lit 1),
    /- negateBound -/
    .compute .sub negSearchBound (lit 0) (reg searchBound),
    .jump search
  ]

end HadamardCount.Listing.Machine.Code.SecondSetup
