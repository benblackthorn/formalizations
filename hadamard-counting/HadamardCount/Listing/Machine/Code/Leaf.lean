/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Listing.Machine.Code.Addresses

/-!
# Check of a pivot search leaf

The leaf check reconstructs a candidate, tests it and writes its record if it passes.
-/

public section

namespace HadamardCount.Listing.Machine.Code.Leaf

open Reg

/-- Jump label starting candidate reconstruction for the current row. -/
abbrev reconstructRow (base : ℕ) : ℕ := base + 3
/-- Jump label initializing the numerator sum for one candidate matrix entry. -/
abbrev reconstructEntry (base : ℕ) : ℕ := base + 4
/-- Jump label adding one pivot-row term to the candidate entry numerator. -/
abbrev numeratorTerm (base : ℕ) : ℕ := base + 7
/-- Jump label checking exact division by `denominator` and storing a candidate entry. -/
abbrev divideNumerator (base : ℕ) : ℕ := base + 17
/-- Jump label starting the check that candidate pivot rows match the pivot matrix. -/
abbrev startPivotTest (base : ℕ) : ℕ := base + 27
/-- Jump label preparing offsets to compare one pivot row against the candidate matrix. -/
abbrev testPivotRow (base : ℕ) : ℕ := base + 30
/-- Jump label comparing one entry of a pivot row in the candidate and pivot matrices. -/
abbrev testPivotEntry (base : ℕ) : ℕ := base + 34
/-- Jump label starting the Gram product check for the reconstructed candidate. -/
abbrev startGramTest (base : ℕ) : ℕ := base + 43
/-- Jump label preparing row offsets for one row of the candidate Gram check. -/
abbrev testGramRow (base : ℕ) : ℕ := base + 45
/-- Jump label initializing the dot product for one entry of the candidate Gram check. -/
abbrev testGramEntry (base : ℕ) : ℕ := base + 48
/-- Jump label accumulating one coordinate product in the candidate Gram check. -/
abbrev gramTerm (base : ℕ) : ℕ := base + 52
/-- Jump label comparing a candidate row dot product against the input Gram entry. -/
abbrev compareGramEntry (base : ℕ) : ℕ := base + 60
/-- Jump label starting the alphabet and entry-bound check on the candidate matrix. -/
abbrev startEntryTest (base : ℕ) : ℕ := base + 66
/-- Jump label checking one candidate entry against the alphabet and magnitude bound. -/
abbrev testEntry (base : ℕ) : ℕ := base + 70
/-- Jump label testing that a candidate entry lies in `{-1, 0, 1}` for ternary matrices. -/
abbrev testTernary (base : ℕ) : ℕ := base + 76
/-- Jump label testing a candidate entry against `entryLimit` and advancing the loop. -/
abbrev testBound (base : ℕ) : ℕ := base + 78
/-- Jump label starting output of an accepted candidate matrix record. -/
abbrev startOutput (base : ℕ) : ℕ := base + 82
/-- Jump label appending one candidate matrix entry to the current output record. -/
abbrev outputEntry (base : ℕ) : ℕ := base + 84
/-- Jump label ending the current candidate matrix output record. -/
abbrev endRecord (base : ℕ) : ℕ := base + 88
/-- Jump label returning control from the leaf check to the pivot search. -/
abbrev returnToSearch (base : ℕ) : ℕ := base + 89

/-- The leaf check, with a return to the pivot search. -/
@[expose] def code (base pivotReturn : ℕ) : Program :=
  [
    .assign leafRow (lit 0),
    .jumpIf .eq (inp 0) (lit 0) (startPivotTest base),
    .jumpIf .eq (inp 1) (lit 0) (startPivotTest base),
    /- reconstructRow -/
    .assign leafColumn (lit 0),
    /- reconstructEntry -/
    .assign leafSum (lit 0),
    .assign leafPivot (lit 0),
    .jumpIf .eq (reg leafPivot) (reg rank) (divideNumerator base),
    /- numeratorTerm -/
    .compute .mul leafOffset (reg leafRow) (reg rank),
    .compute .add leafOffset (reg leafOffset) (reg leafPivot),
    .load leafX (offsets 0 coefficientsBase leafOffset),
    .compute .mul leafOffset (reg leafPivot) (inp 1),
    .compute .add leafOffset (reg leafOffset) (reg leafColumn),
    .load leafY (offsets 0 pivotMatrixBase leafOffset),
    .compute .mul leafX (reg leafX) (reg leafY),
    .compute .add leafSum (reg leafSum) (reg leafX),
    .compute .add leafPivot (reg leafPivot) (lit 1),
    .jumpIf .lt (reg leafPivot) (reg rank) (numeratorTerm base),
    /- divideNumerator -/
    .compute .div leafX (reg leafSum) (reg denominator),
    .compute .mul leafY (reg denominator) (reg leafX),
    .jumpIf .ne (reg leafY) (reg leafSum) (returnToSearch base),
    .compute .mul leafOffset (reg leafRow) (inp 1),
    .compute .add leafOffset (reg leafOffset) (reg leafColumn),
    .store (offsets 0 candidateBase leafOffset) (reg leafX),
    .compute .add leafColumn (reg leafColumn) (lit 1),
    .jumpIf .lt (reg leafColumn) (inp 1) (reconstructEntry base),
    .compute .add leafRow (reg leafRow) (lit 1),
    .jumpIf .lt (reg leafRow) (inp 0) (reconstructRow base),
    /- startPivotTest -/
    .assign leafPivot (lit 0),
    .jumpIf .eq (reg leafPivot) (reg rank) (startGramTest base),
    .jumpIf .eq (inp 1) (lit 0) (startGramTest base),
    /- testPivotRow -/
    .load leafX (offsets 0 pivotRowsBase leafPivot),
    .compute .mul leafRowOffset (reg leafX) (inp 1),
    .compute .mul leafOtherOffset (reg leafPivot) (inp 1),
    .assign leafColumn (lit 0),
    /- testPivotEntry -/
    .compute .add leafOffset (reg leafRowOffset) (reg leafColumn),
    .load leafX (offsets 0 candidateBase leafOffset),
    .compute .add leafOffset (reg leafOtherOffset) (reg leafColumn),
    .load leafY (offsets 0 pivotMatrixBase leafOffset),
    .jumpIf .ne (reg leafX) (reg leafY) (returnToSearch base),
    .compute .add leafColumn (reg leafColumn) (lit 1),
    .jumpIf .lt (reg leafColumn) (inp 1) (testPivotEntry base),
    .compute .add leafPivot (reg leafPivot) (lit 1),
    .jumpIf .lt (reg leafPivot) (reg rank) (testPivotRow base),
    /- startGramTest -/
    .assign leafRow (lit 0),
    .jumpIf .eq (reg leafRow) (inp 0) (startEntryTest base),
    /- testGramRow -/
    .compute .mul leafRowOffset (reg leafRow) (inp 1),
    .compute .mul leafGramOffset (reg leafRow) (inp 0),
    .assign leafColumn (lit 0),
    /- testGramEntry -/
    .compute .mul leafOtherOffset (reg leafColumn) (inp 1),
    .assign leafSum (lit 0),
    .assign leafCoordinate (lit 0),
    .jumpIf .eq (reg leafCoordinate) (inp 1) (compareGramEntry base),
    /- gramTerm -/
    .compute .add leafOffset (reg leafRowOffset) (reg leafCoordinate),
    .load leafX (offsets 0 candidateBase leafOffset),
    .compute .add leafOffset (reg leafOtherOffset) (reg leafCoordinate),
    .load leafY (offsets 0 candidateBase leafOffset),
    .compute .mul leafX (reg leafX) (reg leafY),
    .compute .add leafSum (reg leafSum) (reg leafX),
    .compute .add leafCoordinate (reg leafCoordinate) (lit 1),
    .jumpIf .lt (reg leafCoordinate) (inp 1) (gramTerm base),
    /- compareGramEntry -/
    .loadInput leafY (offsets 4 leafGramOffset leafColumn),
    .jumpIf .ne (reg leafSum) (reg leafY) (returnToSearch base),
    .compute .add leafColumn (reg leafColumn) (lit 1),
    .jumpIf .lt (reg leafColumn) (inp 0) (testGramEntry base),
    .compute .add leafRow (reg leafRow) (lit 1),
    .jumpIf .lt (reg leafRow) (inp 0) (testGramRow base),
    /- startEntryTest -/
    .assign leafOffset (lit 0),
    .compute .mul leafCells (inp 0) (inp 1),
    .jumpIf .eq (reg leafOffset) (reg leafCells) (startOutput base),
    .compute .sub leafNegBound (lit 0) (reg entryLimit),
    /- testEntry -/
    .load leafX (offsets 0 candidateBase leafOffset),
    .jumpIf .eq (inp 2) (lit 2) (testBound base),
    .jumpIf .eq (inp 2) (lit 1) (testTernary base),
    .jumpIf .eq (reg leafX) (lit 1) (testBound base),
    .jumpIf .eq (reg leafX) (lit (-1)) (testBound base),
    .jump (returnToSearch base),
    /- testTernary -/
    .jumpIf .lt (reg leafX) (lit (-1)) (returnToSearch base),
    .jumpIf .gt (reg leafX) (lit 1) (returnToSearch base),
    /- testBound -/
    .jumpIf .gt (reg leafX) (reg entryLimit) (returnToSearch base),
    .jumpIf .lt (reg leafX) (reg leafNegBound) (returnToSearch base),
    .compute .add leafOffset (reg leafOffset) (lit 1),
    .jumpIf .lt (reg leafOffset) (reg leafCells) (testEntry base),
    /- startOutput -/
    .assign leafOffset (lit 0),
    .jumpIf .eq (reg leafOffset) (reg leafCells) (endRecord base),
    /- outputEntry -/
    .load leafX (offsets 0 candidateBase leafOffset),
    .append (reg leafX),
    .compute .add leafOffset (reg leafOffset) (lit 1),
    .jumpIf .lt (reg leafOffset) (reg leafCells) (outputEntry base),
    /- endRecord -/
    .endRecord,
    /- returnToSearch -/
    .jump pivotReturn
  ]

end HadamardCount.Listing.Machine.Code.Leaf
