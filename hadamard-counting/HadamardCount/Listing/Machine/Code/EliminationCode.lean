/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Code.Addresses

/-!
# Bareiss elimination and certificate

The elimination selects pivot rows, runs fraction-free Gauss-Jordan elimination and
checks the resulting certificate. It enters the full search on failure.
-/

public section

namespace HadamardCount.Listing.Machine.Code.Elimination

open Reg

/-- Set the index to zero and jump to `done` at a zero bound. With a nonnegative bound,
this starts the trial over `[0, bound)`. -/
@[expose] def startLoop (index : ℕ) (bound : Operand) (done : ℕ) : Program := [
  .assign index (lit 0),
  .jumpIf .eq (reg index) bound done]

/-- Advance the index of a loop and repeat while it is below its bound. -/
@[expose] def nextLoop (index : ℕ) (bound : Operand) (repeatAt : ℕ) : Program := [
  .compute .add index (reg index) (lit 1),
  .jumpIf .lt (reg index) bound repeatAt]

/-- Check a square grid in row order, starting with the row in tableRow. -/
@[expose] def checkAll (bound : Operand) (columnTest rowTest : ℕ) (test : Program) : Program :=
  [.assign tableColumn (lit 0)] ++ test ++
    nextLoop tableColumn bound columnTest ++ nextLoop tableRow bound rowTest

/-- Obtain the row and column of the next cell of a grid. -/
@[expose] def gridIndices (rowIndex columnIndex : ℕ) (columns : Operand) : Program := [
  .compute .div rowIndex (reg tableIndex) columns,
  .compute .mod columnIndex (reg tableIndex) columns]

/-- Read the indexed entry of the current grid. -/
@[expose] def gridRead (destination : ℕ) (rowIndex columns columnIndex : Operand) : Program := [
  .compute .mul tableOffset rowIndex columns,
  .compute .add tableOffset (reg tableOffset) columnIndex,
  .load destination (offsets 0 readTable tableOffset)]

/-- Check that the word in a register is within the coefficient bound. -/
@[expose] def checked (word failAt : ℕ) : Program := [
  .jumpIf .gt (reg word) (reg positiveCap) failAt,
  .jumpIf .lt (reg word) (reg negativeCap) failAt]

/-- Check the exact quotient in a fraction-free update and store it in quotientValue. -/
@[expose] def exactQuotient (failAt : ℕ) : Program := [
  .compute .mul workY (reg pivot) (reg workX),
  .compute .mul workZ (reg workA) (reg workC),
  .compute .sub workZ (reg workY) (reg workZ),
  .jumpIf .eq (reg previousPivot) (lit 0) failAt,
  .compute .mod remainder (reg workZ) (reg previousPivot),
  .jumpIf .ne (reg remainder) (lit 0) failAt,
  .compute .div quotientValue (reg workZ) (reg previousPivot)
  ] ++ checked quotientValue failAt

/-- Store the next value produced by a fill and advance to the next unfilled cell. -/
@[expose] def fill (arrayBase value : ℕ) (count : Operand) (body : ℕ) : Program :=
  [.store (offsets 0 arrayBase tableIndex) (reg value)] ++ nextLoop tableIndex count body

/-- Fill a row-major grid with the entries produced by the cell block. -/
@[expose] def grid (arrayBase value : ℕ) (columns count : Operand) (cellAt : ℕ)
    (cell : Program) : Program :=
  gridIndices tableRow tableColumn columns ++ cell ++ fill arrayBase value count cellAt

/-- Form the checked sum of the terms read from the highest index to the lowest. -/
@[expose] def dotSum (addTerm done failAt : ℕ) : Program := [
  .assign certificateSum (lit 0),
  .jumpIf .eq (reg workA) (lit 0) done,
  .compute .sub workA (reg workA) (lit 1),
  .load workZ (offsets 0 termsBase workA),
  .compute .add certificateSum (reg workZ) (reg certificateSum)
  ] ++ checked certificateSum failAt ++ [
  .jumpIf .gt (reg workA) (lit 0) addTerm]

/-- Jump label of the loop doubling the power of two to measure the Gram entry bit width. -/
abbrev doubleGram (base : ℕ) : ℕ := base + 4
/-- Jump label computing the elimination coefficient bit width and starting the cap loop. -/
abbrev coefficientWidth (base : ℕ) : ℕ := base + 7
/-- Jump label of the loop doubling `positiveCap` to form the coefficient magnitude cap. -/
abbrev doubleCap (base : ℕ) : ℕ := base + 16
/-- Jump label initializing the loop that loads the input Gram matrix into the first table. -/
abbrev selectPivots (base : ℕ) : ℕ := base + 32
/-- Jump label of the loop body reading and bounds-checking one input Gram entry. -/
abbrev readGramEntry (base : ℕ) : ℕ := base + 34
/-- Jump label initializing table pointers and starting the Schur pivot-selection loop. -/
abbrev startSelection (base : ℕ) : ℕ := base + 43
/-- Jump label testing the next diagonal entry for pivot selection. -/
abbrev selectRow (base : ℕ) : ℕ := base + 49
/-- Jump label of the loop body updating one cell during Schur elimination. -/
abbrev updateSchurCell (base : ℕ) : ℕ := base + 59
/-- Jump label advancing to the next candidate pivot row in the selection loop. -/
abbrev nextSelection (base : ℕ) : ℕ := base + 86
/-- Jump label checking the selected rank and starting the augmented-grid fill loop. -/
abbrev checkRank (base : ℕ) : ℕ := base + 88
/-- Jump label of the loop body filling one cell of the augmented elimination grid. -/
abbrev readAugmentedCell (base : ℕ) : ℕ := base + 94
/-- Jump label loading the source column index for a left-block cell of the augmented grid. -/
abbrev readPivotColumn (base : ℕ) : ℕ := base + 100
/-- Jump label loading and checking the input Gram entry for an augmented-grid cell. -/
abbrev readAugmentedEntry (base : ℕ) : ℕ := base + 101
/-- Jump label initializing the fraction-free Gauss-Jordan elimination loop. -/
abbrev startGaussJordan (base : ℕ) : ℕ := base + 108
/-- Jump label of one pivot step in fraction-free Gauss-Jordan elimination. -/
abbrev gaussJordanStep (base : ℕ) : ℕ := base + 111
/-- Jump label of the loop body updating one cell during a Gauss-Jordan step. -/
abbrev gaussJordanCell (base : ℕ) : ℕ := base + 116
/-- Jump label copying an entry unchanged on the active pivot row in Gauss-Jordan. -/
abbrev keepPivotRow (base : ℕ) : ℕ := base + 139
/-- Jump label zeroing an off-diagonal entry in the active pivot column in Gauss-Jordan. -/
abbrev zeroPivotColumn (base : ℕ) : ℕ := base + 143
/-- Jump label storing the updated Gauss-Jordan cell and advancing the table index. -/
abbrev writeGaussJordanCell (base : ℕ) : ℕ := base + 144
/-- Jump label recording the common denominator and starting the coefficient copy loop. -/
abbrev startCoefficients (base : ℕ) : ℕ := base + 153
/-- Jump label of the loop body copying one transposed elimination coefficient. -/
abbrev readCoefficient (base : ℕ) : ℕ := base + 157
/-- Jump label verifying the denominator and rank before checking pivot-row distinctness. -/
abbrev checkDenominator (base : ℕ) : ℕ := base + 166
/-- Jump label of the outer loop checking distinctness of selected pivot rows. -/
abbrev distinctRow (base : ℕ) : ℕ := base + 170
/-- Jump label comparing one pair of selected pivot row indices for equality. -/
abbrev distinctPair (base : ℕ) : ℕ := base + 171
/-- Jump label advancing to the next pair in the pivot-row distinctness check. -/
abbrev nextDistinctPair (base : ℕ) : ℕ := base + 175
/-- Jump label starting the row loop for the Gram certificate check. -/
abbrev startGramCertificate (base : ℕ) : ℕ := base + 179
/-- Jump label of the outer row loop in the Gram certificate check. -/
abbrev certificateRow (base : ℕ) : ℕ := base + 181
/-- Jump label checking one Gram matrix entry in the certificate verification. -/
abbrev certificateCell (base : ℕ) : ℕ := base + 182
/-- Jump label computing and storing one product term of a certificate equation. -/
abbrev certificateTerm (base : ℕ) : ℕ := base + 191
/-- Jump label starting the checked summation of stored certificate terms. -/
abbrev startTermSum (base : ℕ) : ℕ := base + 205
/-- Jump label of the loop body accumulating one stored certificate term. -/
abbrev addTerm (base : ℕ) : ℕ := base + 207
/-- Jump label comparing the scaled Gram entry against the accumulated certificate sum. -/
abbrev checkCertificateCell (base : ℕ) : ℕ := base + 213
/-- Jump label for an accepted elimination certificate, jumping to pivot copy. -/
abbrev accepted (base : ℕ) : ℕ := base + 218
/-- Jump label for a rejected elimination attempt, jumping to full search setup. -/
abbrev rejected (base : ℕ) : ℕ := base + 219

/-- Propose a pivot plan and test its certificate. The two exits are the pivot Gram copy
and the full search setup. -/
@[expose] def code (base pivotCopy fullSetup : ℕ) : Program :=
  [
    .compute .add workX (lit 2) (reg maximumEntry),
    .assign gramBitCount (lit 0),
    .assign workY (lit 1),
    .jumpIf .ge (reg workY) (reg workX) (coefficientWidth base),
    /- doubleGram -/
    .compute .add workY (reg workY) (reg workY),
    .compute .add gramBitCount (reg gramBitCount) (lit 1),
    .jumpIf .lt (reg workY) (reg workX) (doubleGram base),
    /- coefficientWidth -/
    .compute .add workX (inp 0) (inp 1),
    .compute .add workX (reg workX) (lit 2),
    .compute .add workY (reg gramBitCount) (inp 0),
    .compute .add workY (reg workY) (lit 2),
    .compute .mul coefficientBits (reg workX) (reg workY),
    .compute .mul coefficientBits (reg coefficientBits) (lit 4),
    .compute .add coefficientBits (reg coefficientBits) (lit 4),
    .assign positiveCap (lit 1),
    .assign pivotIndex (lit 0),
    /- doubleCap -/
    .compute .add positiveCap (reg positiveCap) (reg positiveCap)
  ] ++
  nextLoop pivotIndex (reg coefficientBits) (doubleCap base) ++
  [
    .compute .sub negativeCap (lit 0) (reg positiveCap),
    .compute .mul workX (inp 1) (inp 1),
    .compute .mul workX (reg workX) (lit 4),
    .compute .add pivotRowsBase (reg workX) (lit 132),
    .compute .mul gramCells (inp 0) (inp 0),
    .compute .add firstTableBase (reg pivotRowsBase) (inp 0),
    .compute .add workX (reg gramCells) (reg gramCells),
    .compute .add secondTableBase (reg firstTableBase) (reg workX),
    .compute .add termsBase (reg secondTableBase) (reg workX),
    .compute .add coefficientsBase (reg termsBase) (inp 0),
    .compute .add candidateBase (reg coefficientsBase) (reg gramCells),
    .compute .mul workX (inp 0) (inp 1),
    .compute .add fullStackBase (reg candidateBase) (reg workX),
  ] ++
  /- selectPivots -/
  startLoop tableIndex (reg gramCells) (startSelection base) ++
  /- readGramEntry -/
  grid firstTableBase workZ (inp 0) (reg gramCells) (readGramEntry base)
    ([
      .compute .mul workX (reg tableRow) (inp 0),
      .loadInput workZ (offsets 4 workX tableColumn)
      ] ++
    checked workZ (rejected base)) ++
  [
    /- startSelection -/
    .assign readTable (reg firstTableBase),
    .assign writeTable (reg secondTableBase),
    .assign previousPivot (lit 1),
    .assign rank (lit 0)
  ] ++
  startLoop pivotIndex (inp 0) (checkRank base) ++
  /- selectRow -/
  gridRead pivot (reg pivotIndex) (inp 0) (reg pivotIndex) ++
  [
    .jumpIf .lt (reg pivot) (lit 0) (rejected base),
    .jumpIf .eq (reg pivot) (lit 0) (nextSelection base),
    .jumpIf .ge (reg rank) (inp 1) (rejected base),
    .jumpIf .ge (reg rank) (inp 0) (rejected base),
    .store (offsets 0 pivotRowsBase rank) (reg pivotIndex),
    .compute .add rank (reg rank) (lit 1),
    .assign tableIndex (lit 0),
  ] ++
  /- updateSchurCell -/
  grid writeTable quotientValue (inp 0) (reg gramCells) (updateSchurCell base)
    (gridRead workX (reg tableRow) (inp 0) (reg tableColumn) ++
    gridRead workA (reg tableRow) (inp 0) (reg pivotIndex) ++
    gridRead workC (reg pivotIndex) (inp 0) (reg tableColumn) ++
    exactQuotient (rejected base)) ++
  [
    .assign workX (reg readTable),
    .assign readTable (reg writeTable),
    .assign writeTable (reg workX),
    .assign previousPivot (reg pivot),
  ] ++
  /- nextSelection -/
  nextLoop pivotIndex (inp 0) (selectRow base) ++
  [
    /- checkRank -/
    .jumpIf .gt (reg rank) (inp 0) (rejected base),
    .jumpIf .gt (reg rank) (inp 1) (rejected base),
    .compute .add augmentedColumns (reg rank) (inp 0),
    .compute .mul tableCells (reg rank) (reg augmentedColumns)
  ] ++
  startLoop tableIndex (reg tableCells) (startGaussJordan base) ++
  /- readAugmentedCell -/
  grid readTable workZ (reg augmentedColumns) (reg tableCells) (readAugmentedCell base)
    ([
      .load gramRow (offsets 0 pivotRowsBase tableRow),
      .jumpIf .lt (reg tableColumn) (reg rank) (readPivotColumn base),
      .compute .sub gramColumn (reg tableColumn) (reg rank),
      .jump (readAugmentedEntry base),
      /- readPivotColumn -/
      .load gramColumn (offsets 0 pivotRowsBase tableColumn),
      /- readAugmentedEntry -/
      .compute .mul workX (reg gramRow) (inp 0),
      .loadInput workZ (offsets 4 workX gramColumn)
      ] ++
    checked workZ (rejected base)) ++
  [
    /- startGaussJordan -/
    .assign previousPivot (lit 1)
  ] ++
  startLoop pivotIndex (reg rank) (startCoefficients base) ++
  /- gaussJordanStep -/
  gridRead pivot (reg pivotIndex) (reg augmentedColumns) (reg pivotIndex) ++
  [
    .jumpIf .le (reg pivot) (lit 0) (rejected base),
    .assign tableIndex (lit 0),
  ] ++
  /- gaussJordanCell -/
  grid writeTable quotientValue (reg augmentedColumns) (reg tableCells) (gaussJordanCell base)
    ([
      .jumpIf .eq (reg tableRow) (reg pivotIndex) (keepPivotRow base),
      .jumpIf .eq (reg tableColumn) (reg pivotIndex) (zeroPivotColumn base)
      ] ++
    gridRead workX (reg tableRow) (reg augmentedColumns) (reg tableColumn) ++
    gridRead workA (reg tableRow) (reg augmentedColumns) (reg pivotIndex) ++
    gridRead workC (reg pivotIndex) (reg augmentedColumns) (reg tableColumn) ++
    exactQuotient (rejected base) ++
      [
      .jump (writeGaussJordanCell base),
      ] ++
    /- keepPivotRow -/
    gridRead quotientValue (reg tableRow) (reg augmentedColumns) (reg tableColumn) ++
      [
      .jump (writeGaussJordanCell base),
      /- zeroPivotColumn -/
      .assign quotientValue (lit 0),
      ]) ++
  [
    .assign workX (reg readTable),
    .assign readTable (reg writeTable),
    .assign writeTable (reg workX),
    .assign previousPivot (reg pivot)
  ] ++
  nextLoop pivotIndex (reg rank) (gaussJordanStep base) ++
  [
    /- startCoefficients -/
    .assign denominator (reg previousPivot),
    .compute .mul tableCells (inp 0) (reg rank)
  ] ++
  startLoop tableIndex (reg tableCells) (checkDenominator base) ++
  /- readCoefficient -/
  gridIndices tableRow workA (reg rank) ++
  [
    .compute .add gramColumn (reg rank) (reg tableRow)
  ] ++
  gridRead workX (reg workA) (reg augmentedColumns) (reg gramColumn) ++
  fill coefficientsBase workX (reg tableCells) (readCoefficient base) ++
  [
    /- checkDenominator -/
    .jumpIf .le (reg denominator) (lit 0) (rejected base),
    .jumpIf .gt (reg rank) (inp 1) (rejected base)
  ] ++
  startLoop tableRow (reg rank) (startGramCertificate base) ++
  /- distinctRow -/
  checkAll (reg rank) (distinctPair base) (distinctRow base)
    ([
      /- distinctPair -/
      .load workX (offsets 0 pivotRowsBase tableRow),
      .load workY (offsets 0 pivotRowsBase tableColumn),
      .jumpIf .ne (reg workX) (reg workY) (nextDistinctPair base),
      .jumpIf .ne (reg tableRow) (reg tableColumn) (rejected base),
    ]) ++
  /- startGramCertificate -/
  startLoop tableRow (inp 0) (accepted base) ++
  /- certificateRow -/
  checkAll (inp 0) (certificateCell base) (certificateRow base)
    ([
      /- certificateCell -/
      .compute .mul workX (reg tableRow) (inp 0),
      .loadInput gramEntry (offsets 4 workX tableColumn)
      ] ++
    checked gramEntry (rejected base) ++
      [
      .compute .mul scaledGramEntry (reg denominator) (reg gramEntry)
      ] ++
    checked scaledGramEntry (rejected base) ++
    startLoop workA (reg rank) (startTermSum base) ++
      [
      /- certificateTerm -/
      .compute .mul tableOffset (reg tableRow) (reg rank),
      .compute .add tableOffset (reg tableOffset) (reg workA),
      .load workC (offsets 0 coefficientsBase tableOffset),
      .load workX (offsets 0 pivotRowsBase workA),
      .compute .mul workX (reg workX) (inp 0),
      .loadInput gramEntry (offsets 4 workX tableColumn)
      ] ++
    checked gramEntry (rejected base) ++
      [
      .compute .mul workZ (reg workC) (reg gramEntry)
      ] ++
    checked workZ (rejected base) ++
      [
      .store (offsets 0 termsBase workA) (reg workZ)
      ] ++
    nextLoop workA (reg rank) (certificateTerm base) ++
    /- startTermSum -/
    dotSum (addTerm base) (checkCertificateCell base) (rejected base) ++
      [
      /- checkCertificateCell -/
      .jumpIf .ne (reg scaledGramEntry) (reg certificateSum) (rejected base)
      ]) ++
  [
    /- accepted -/
    .jump pivotCopy,
    /- rejected -/
    .jump fullSetup
  ]

end HadamardCount.Listing.Machine.Code.Elimination
