/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Code.Addresses

/-!
# Depth-first search

Both searches test the newest row, scan the next row and return through the same stack.
The full search writes its leaf directly. The pivot search copies its leaf for reconstruction.
-/

public section

namespace HadamardCount.Listing.Machine.Code.Search

open Reg

/-- Set the stack base of the full search. -/
@[expose] def fullStart : Program := [
  .compute .add rowCells (inp 1) (inp 1),
  .compute .add stackBase (reg fullStackBase) (lit 2)]

/-- Set the stack and leaf matrix bases of the pivot search using only n. -/
@[expose] def pivotStart : Program := [
  .compute .add rowCells (inp 1) (inp 1),
  .compute .mul stackBase (inp 1) (inp 1),
  .compute .add pivotMatrixBase (reg stackBase) (lit pivotGramBase),
  .compute .add stackBase (reg stackBase) (reg stackBase),
  .compute .add stackBase (reg stackBase) (lit 130)]

/-- Jump label starting the validity test for the newest row on the search stack. -/
abbrev testNode (base : ℕ) : ℕ := base + 7
/-- Jump label checking that a coordinate of the newest row is nonzero for binary matrices. -/
abbrev testLetter (base : ℕ) : ℕ := base + 12
/-- Jump label initializing the inner-product checks against earlier rows on the stack. -/
abbrev startPairs (base : ℕ) : ℕ := base + 16
/-- Jump label starting the dot-product computation between the newest row and an earlier row. -/
abbrev testPair (base : ℕ) : ℕ := base + 21
/-- Jump label accumulating one coordinate product of the newest and earlier rows. -/
abbrev dotCoordinate (base : ℕ) : ℕ := base + 25
/-- Jump label checking a row dot product against both symmetric Gram entries. -/
abbrev comparePair (base : ℕ) : ℕ := base + 32
/-- Jump label branching to leaf handling if the tested prefix has all search rows. -/
abbrev testedNode (base : ℕ) : ℕ := base + 40
/-- Jump label starting the coordinate scan for the next row at the current depth. -/
abbrev startScan (base : ℕ) : ℕ := base + 41
/-- Jump label testing the current coordinate trial against the remaining squared norm. -/
abbrev tryCoordinate (base : ℕ) : ℕ := base + 47
/-- Jump label testing that the remaining squared norm is zero at the final coordinate. -/
abbrev scanLeaf (base : ℕ) : ℕ := base + 57
/-- Jump label pushing the completed row onto the search stack and entering `testNode`. -/
abbrev enterChild (base : ℕ) : ℕ := base + 58
/-- Jump label decrementing the current coordinate trial or backtracking a coordinate. -/
abbrev nextTrial (base : ℕ) : ℕ := base + 62
/-- Jump label handling a zero-width row scan by testing whether `remainingNorm` is zero. -/
abbrev scanEmptyRow (base : ℕ) : ℕ := base + 69
/-- Jump label popping the current row and resuming the parent row scan or halting. -/
abbrev returnToParent (base : ℕ) : ℕ := base + 71
/-- Jump label of the halt instruction reached when backtracking from depth zero. -/
abbrev halt (base : ℕ) : ℕ := base + 77
/-- Jump label immediately after `searchBody` where the leaf output block begins. -/
abbrev visitLeaf (base : ℕ) : ℕ := base + 78

/-- The prefix test and row scan, after setting the stack base. -/
@[expose] def searchBody (base : ℕ) (gramBase : ℕ)
    (readGram : ℕ → Address → Instruction) : Program :=
  [
    .assign depth (lit 0),
    .assign rowBase (reg stackBase),
    .compute .add rowEnd (reg rowBase) (reg rowCells),
    .compute .sub rowEnd (reg rowEnd) (lit 2),
    .compute .sub levelAddress (reg stackBase) (lit 2),
    .jumpIf .eq (reg depth) (reg searchRows) (visitLeaf base),
    .jump (startScan base),
    /- testNode -/
    .compute .sub newestRow (reg depth) (lit 1),
    .compute .sub newestBase (reg rowBase) (reg rowCells),
    .jumpIf .ne (inp 2) (lit 0) (startPairs base),
    .assign firstAddress (reg newestBase),
    .jumpIf .eq (reg firstAddress) (reg rowBase) (startPairs base),
    /- testLetter -/
    .load trial (offset 1 firstAddress),
    .jumpIf .eq (reg trial) (lit 0) (returnToParent base),
    .compute .add firstAddress (reg firstAddress) (lit 2),
    .jumpIf .lt (reg firstAddress) (reg rowBase) (testLetter base),
    /- startPairs -/
    .jumpIf .eq (reg newestRow) (lit 0) (testedNode base),
    .assign oldRow (lit 0),
    .assign oldBase (reg stackBase),
    .compute .mul newestOffset (reg newestRow) (reg searchRows),
    .assign oldOffset (lit 0),
    /- testPair -/
    .assign dotProduct (lit 0),
    .assign firstAddress (reg newestBase),
    .assign secondAddress (reg oldBase),
    .jumpIf .eq (reg firstAddress) (reg rowBase) (comparePair base),
    /- dotCoordinate -/
    .load trial (offset 1 firstAddress),
    .load factor (offset 1 secondAddress),
    .compute .mul factor (reg trial) (reg factor),
    .compute .add dotProduct (reg dotProduct) (reg factor),
    .compute .add firstAddress (reg firstAddress) (lit 2),
    .compute .add secondAddress (reg secondAddress) (lit 2),
    .jumpIf .lt (reg firstAddress) (reg rowBase) (dotCoordinate base),
    /- comparePair -/
    readGram factor (offsets gramBase newestOffset oldRow),
    .jumpIf .ne (reg dotProduct) (reg factor) (returnToParent base),
    readGram factor (offsets gramBase oldOffset newestRow),
    .jumpIf .ne (reg dotProduct) (reg factor) (returnToParent base),
    .compute .add oldRow (reg oldRow) (lit 1),
    .compute .add oldOffset (reg oldOffset) (reg searchRows),
    .compute .add oldBase (reg oldBase) (reg rowCells),
    .jumpIf .lt (reg oldRow) (reg newestRow) (testPair base),
    /- testedNode -/
    .jumpIf .eq (reg depth) (reg searchRows) (visitLeaf base),
    /- startScan -/
    .compute .mul targetOffset (reg depth) (reg searchStride),
    readGram remainingNorm (offset gramBase targetOffset),
    .jumpIf .eq (reg rowCells) (lit 0) (scanEmptyRow base),
    .compute .add levelAddress (reg levelAddress) (lit 2),
    .store (offset 0 levelAddress) (reg remainingNorm),
    .store (offset 1 levelAddress) (reg searchBound),
    /- tryCoordinate -/
    .load trial (offset 1 levelAddress),
    .compute .mul trialSquare (reg trial) (reg trial),
    .load remainingNorm (offset 0 levelAddress),
    .jumpIf .gt (reg trialSquare) (reg remainingNorm) (nextTrial base),
    .compute .sub remainingNorm (reg remainingNorm) (reg trialSquare),
    .jumpIf .eq (reg levelAddress) (reg rowEnd) (scanLeaf base),
    .compute .add levelAddress (reg levelAddress) (lit 2),
    .store (offset 0 levelAddress) (reg remainingNorm),
    .store (offset 1 levelAddress) (reg searchBound),
    .jump (tryCoordinate base),
    /- scanLeaf -/
    .jumpIf .ne (reg remainingNorm) (lit 0) (nextTrial base),
    /- enterChild -/
    .compute .add depth (reg depth) (lit 1),
    .compute .add rowBase (reg rowBase) (reg rowCells),
    .compute .add rowEnd (reg rowEnd) (reg rowCells),
    .jump (testNode base),
    /- nextTrial -/
    .load trial (offset 1 levelAddress),
    .compute .sub trial (reg trial) (lit 1),
    .store (offset 1 levelAddress) (reg trial),
    .jumpIf .ge (reg trial) (reg negSearchBound) (tryCoordinate base),
    .compute .sub levelAddress (reg levelAddress) (lit 2),
    .jumpIf .lt (reg levelAddress) (reg rowBase) (returnToParent base),
    .jump (nextTrial base),
    /- scanEmptyRow -/
    .jumpIf .ne (reg remainingNorm) (lit 0) (returnToParent base),
    .jump (enterChild base),
    /- returnToParent -/
    .jumpIf .eq (reg depth) (lit 0) (halt base),
    .compute .sub depth (reg depth) (lit 1),
    .compute .sub rowBase (reg rowBase) (reg rowCells),
    .compute .sub rowEnd (reg rowEnd) (reg rowCells),
    .jumpIf .eq (reg rowCells) (lit 0) (returnToParent base),
    .jump (nextTrial base),
    /- halt -/
    .halt
  ]

namespace FullOutput

/-- Jump label starting output of one row from the full-search stack. -/
abbrev writeRow (base : ℕ) : ℕ := base + 4
/-- Jump label appending one stack entry to the output record and advancing the loop. -/
abbrev writeEntry (base : ℕ) : ℕ := base + 6
/-- Jump label terminating the full-search output record and resuming the search. -/
abbrev endRecord (base : ℕ) : ℕ := base + 13

/-- Write one record and return to the preceding row. -/
@[expose] def code (base resumeSearch : ℕ) : Program :=
  [
    .assign outputRowBase (reg stackBase),
    .jumpIf .eq (reg searchRows) (lit 0) (endRecord base),
    .jumpIf .eq (reg rowCells) (lit 0) (endRecord base),
    .assign outputRow (lit 0),
    /- writeRow -/
    .compute .add outputRowEnd (reg outputRowBase) (reg rowCells),
    .compute .sub firstAddress (reg outputRowEnd) (lit 1),
    /- writeEntry -/
    .load trial (offset 0 firstAddress),
    .append (reg trial),
    .compute .sub firstAddress (reg firstAddress) (lit 2),
    .jumpIf .gt (reg firstAddress) (reg outputRowBase) (writeEntry base),
    .assign outputRowBase (reg outputRowEnd),
    .compute .add outputRow (reg outputRow) (lit 1),
    .jumpIf .lt (reg outputRow) (reg searchRows) (writeRow base),
    /- endRecord -/
    .endRecord,
    .jump resumeSearch
  ]

end FullOutput

namespace PivotOutput

/-- Jump label starting the copy of one pivot row from the search stack. -/
abbrev copyRow (base : ℕ) : ℕ := base + 5
/-- Jump label copying one stack entry into the pivot matrix buffer and advancing. -/
abbrev copyEntry (base : ℕ) : ℕ := base + 7
/-- Jump label transferring control from pivot-row copy to the leaf check block. -/
abbrev checkLeaf (base : ℕ) : ℕ := base + 15

/-- Copy the pivot rows into the leaf matrix and enter the leaf check. -/
@[expose] def code (base leafCheck : ℕ) : Program :=
  [
    .assign outputRowBase (reg stackBase),
    .assign pivotMatrixAddress (reg pivotMatrixBase),
    .jumpIf .eq (reg searchRows) (lit 0) (checkLeaf base),
    .jumpIf .eq (reg rowCells) (lit 0) (checkLeaf base),
    .assign outputRow (lit 0),
    /- copyRow -/
    .compute .add outputRowEnd (reg outputRowBase) (reg rowCells),
    .compute .sub firstAddress (reg outputRowEnd) (lit 1),
    /- copyEntry -/
    .load trial (offset 0 firstAddress),
    .store (offset 0 pivotMatrixAddress) (reg trial),
    .compute .add pivotMatrixAddress (reg pivotMatrixAddress) (lit 1),
    .compute .sub firstAddress (reg firstAddress) (lit 2),
    .jumpIf .gt (reg firstAddress) (reg outputRowBase) (copyEntry base),
    .assign outputRowBase (reg outputRowEnd),
    .compute .add outputRow (reg outputRow) (lit 1),
    .jumpIf .lt (reg outputRow) (reg searchRows) (copyRow base),
    /- checkLeaf -/
    .jump leafCheck
  ]

end PivotOutput

/-- The full search over the input Gram matrix. -/
@[expose] def fullCode (base : ℕ) : Program :=
  let body := base + fullStart.length
  fullStart ++ searchBody body 4 .loadInput ++
    FullOutput.code (visitLeaf body) (returnToParent body)

/-- The pivot search over the copy of the pivot Gram matrix. -/
@[expose] def pivotCode (base leafCheck : ℕ) : Program :=
  let body := base + pivotStart.length
  pivotStart ++ searchBody body pivotGramBase .load ++ PivotOutput.code (visitLeaf body) leafCheck

end HadamardCount.Listing.Machine.Code.Search
