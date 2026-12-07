/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HadamardCount.Statements.Listing

/-!
# Memory addresses of the listing program

The registers and the bases of the memory arrays used in the listing program.
-/

public section

namespace HadamardCount.Listing.Machine.Code

namespace Reg

/-! ## First setup -/

/-- Register holding the maximum absolute entry of the input Gram matrix. -/
abbrev maximumEntry : ℕ := 0
/-- Register holding the maximum diagonal entry of the input Gram matrix. -/
abbrev maxDiagonal : ℕ := 1
/-- Register recording whether every diagonal entry of the input Gram matrix is nonnegative. -/
abbrev nonnegative : ℕ := 2
/-- Register holding the current row index during first setup. -/
abbrev row : ℕ := 3
/-- Register holding the input address of the current row during first setup. -/
abbrev rowAddress : ℕ := 4
/-- Register holding the current column index during first setup. -/
abbrev column : ℕ := 5
/-- Register holding the current Gram entry during first setup. -/
abbrev entry : ℕ := 6
/-- Register holding the input address of the current diagonal entry. -/
abbrev diagonalAddress : ℕ := 7
/-- Register holding the input stride between consecutive diagonal entries. -/
abbrev diagonalStride : ℕ := 8
/-- Register holding the entry-bound upper limit computed during first setup. -/
abbrev entryLimit : ℕ := 9

/-! ## Second setup -/

/-- Register holding the maximum diagonal entry of the active search Gram matrix. -/
abbrev searchMaxDiagonal : ℕ := 16
/-- Register holding the row count of the active search Gram matrix. -/
abbrev searchRows : ℕ := 17
/-- Register holding the address stride between diagonal entries of the search Gram matrix. -/
abbrev searchStride : ℕ := 18
/-- Register holding the current diagonal index during second setup. -/
abbrev diagonalIndex : ℕ := 19
/-- Register holding the memory address of the current search diagonal entry. -/
abbrev searchDiagonalAddress : ℕ := 20
/-- Register holding the current search diagonal entry value. -/
abbrev diagonalEntry : ℕ := 21
/-- Register holding the clipped nonnegative search entry bound. -/
abbrev searchBound : ℕ := 22
/-- Register holding the negated clipped search entry bound. -/
abbrev negSearchBound : ℕ := 23

/-! ## Pivot copy -/

/-- Register holding the target row count during pivot submatrix copy. -/
abbrev copyRow : ℕ := 24
/-- Register holding the destination address during pivot submatrix copy. -/
abbrev copyAddress : ℕ := 25
/-- Register holding the source pivot row index during pivot submatrix copy. -/
abbrev copyRowIndex : ℕ := 26
/-- Register holding the input row offset during pivot submatrix copy. -/
abbrev copyRowOffset : ℕ := 27
/-- Register holding the target column index during pivot submatrix copy. -/
abbrev copyColumn : ℕ := 28
/-- Register holding the source pivot column index during pivot submatrix copy. -/
abbrev copyColumnIndex : ℕ := 29
/-- Register holding the Gram entry being copied into the pivot submatrix. -/
abbrev copyEntry : ℕ := 30

/-! ## Search -/

/-- Register holding the number of cells per row of the search matrix. -/
abbrev rowCells : ℕ := 31
/-- Register holding the base address of the active search stack. -/
abbrev stackBase : ℕ := 32
/-- Register holding the current recursion depth during backtracking search. -/
abbrev depth : ℕ := 33
/-- Register holding the base address of the current candidate row. -/
abbrev rowBase : ℕ := 34
/-- Register holding the end address of the current candidate row. -/
abbrev rowEnd : ℕ := 35
/-- Register holding the stack-entry address of the current recursion depth. -/
abbrev levelAddress : ℕ := 36
/-- Register holding the index of the newest row being constructed in search. -/
abbrev newestRow : ℕ := 37
/-- Register holding the memory base of the newest row in search. -/
abbrev newestBase : ℕ := 38
/-- Register holding the address of the active coordinate in the newest row. -/
abbrev firstAddress : ℕ := 39
/-- Register holding the current trial integer entry during row search. -/
abbrev trial : ℕ := 40
/-- Register holding the index of an earlier row being checked for inner product. -/
abbrev oldRow : ℕ := 41
/-- Register holding the memory base of an earlier row during inner-product checks. -/
abbrev oldBase : ℕ := 42
/-- Register holding the cell offset within the newest row during inner-product checks. -/
abbrev newestOffset : ℕ := 43
/-- Register holding the cell offset within an earlier row during inner-product checks. -/
abbrev oldOffset : ℕ := 44
/-- Register holding the running dot product between two candidate rows. -/
abbrev dotProduct : ℕ := 45
/-- Register holding the address of an entry in an earlier row during inner-product checks. -/
abbrev secondAddress : ℕ := 46
/-- Register holding an entry value multiplied into the running dot product. -/
abbrev factor : ℕ := 47
/-- Register holding the Gram matrix offset of the target inner product. -/
abbrev targetOffset : ℕ := 48
/-- Register holding the remaining squared norm available for the current row. -/
abbrev remainingNorm : ℕ := 49
/-- Register holding the square of the current trial entry. -/
abbrev trialSquare : ℕ := 50
/-- Register holding the base address of a row being emitted at a leaf. -/
abbrev outputRowBase : ℕ := 51
/-- Register holding the end address of a row being emitted at a leaf. -/
abbrev outputRowEnd : ℕ := 52
/-- Register holding the row index being emitted at a leaf. -/
abbrev outputRow : ℕ := 53
/-- Register holding the base address of the pivot matrix copied at a leaf. -/
abbrev pivotMatrixBase : ℕ := 54
/-- Register holding the current cell address while copying a pivot matrix at a leaf. -/
abbrev pivotMatrixAddress : ℕ := 55

/-! ## Elimination -/

/-- Scratch register `X` used during fraction-free elimination. -/
abbrev workX : ℕ := 56
/-- Register holding the bit length bound of the input Gram matrix. -/
abbrev gramBitCount : ℕ := 57
/-- Scratch register `Y` used during fraction-free elimination. -/
abbrev workY : ℕ := 58
/-- Register holding the bit length bound for elimination coefficients. -/
abbrev coefficientBits : ℕ := 59
/-- Register holding the positive entry cap during elimination. -/
abbrev positiveCap : ℕ := 60
/-- Register holding the current pivot index during elimination. -/
abbrev pivotIndex : ℕ := 61
/-- Register holding the negative entry cap during elimination. -/
abbrev negativeCap : ℕ := 62
/-- Register holding the base address of the selected pivot row indices array. -/
abbrev pivotRowsBase : ℕ := 63
/-- Register holding the total cell count of the input Gram matrix. -/
abbrev gramCells : ℕ := 64
/-- Register holding the base address of the first elimination working table. -/
abbrev firstTableBase : ℕ := 65
/-- Register holding the base address of the second elimination working table. -/
abbrev secondTableBase : ℕ := 66
/-- Register holding the base address of the elimination numerator terms array. -/
abbrev termsBase : ℕ := 67
/-- Register holding the base address of the elimination coefficient table. -/
abbrev coefficientsBase : ℕ := 68
/-- Register holding the base address of the reconstructed candidate matrix. -/
abbrev candidateBase : ℕ := 69
/-- Register holding the base address of the full search stack. -/
abbrev fullStackBase : ℕ := 70
/-- Register holding the step index over elimination table rows. -/
abbrev tableIndex : ℕ := 71
/-- Register holding the current row index in the elimination table. -/
abbrev tableRow : ℕ := 72
/-- Register holding the current column index in the elimination table. -/
abbrev tableColumn : ℕ := 73
/-- Scratch register `Z` used during fraction-free elimination. -/
abbrev workZ : ℕ := 74
/-- Register holding the base address of the elimination source table. -/
abbrev readTable : ℕ := 75
/-- Register holding the base address of the elimination destination table. -/
abbrev writeTable : ℕ := 76
/-- Register holding the previous pivot determinant during Bareiss updates. -/
abbrev previousPivot : ℕ := 77
/-- Register holding the detected rank of the Gram matrix. -/
abbrev rank : ℕ := 78
/-- Register holding the linear cell offset in the elimination table. -/
abbrev tableOffset : ℕ := 79
/-- Register holding the current pivot determinant during Bareiss updates. -/
abbrev pivot : ℕ := 80
/-- Scratch register `A` used for Bareiss cross-multiplication. -/
abbrev workA : ℕ := 81
/-- Scratch register `C` used for Bareiss cross-multiplication. -/
abbrev workC : ℕ := 82
/-- Register holding the exact quotient from integer division during elimination. -/
abbrev quotientValue : ℕ := 83
/-- Register holding the remainder from integer division during elimination. -/
abbrev remainder : ℕ := 84
/-- Register holding the column count of the augmented elimination table. -/
abbrev augmentedColumns : ℕ := 85
/-- Register holding the total cell count of an elimination working table. -/
abbrev tableCells : ℕ := 86
/-- Register holding the Gram row index during elimination certificate verification. -/
abbrev gramRow : ℕ := 87
/-- Register holding the Gram column index during elimination certificate verification. -/
abbrev gramColumn : ℕ := 88
/-- Register holding the common denominator `δ_I` of the pivot plan. -/
abbrev denominator : ℕ := 89
/-- Register holding an entry of the input Gram matrix during certificate checks. -/
abbrev gramEntry : ℕ := 90
/-- Register holding a Gram entry scaled by the pivot denominator. -/
abbrev scaledGramEntry : ℕ := 91
/-- Register holding the accumulated linear combination sum during certificate checks. -/
abbrev certificateSum : ℕ := 92

/-! ## Leaf check -/

/-- Register holding the current row index during leaf reconstruction and checking. -/
abbrev leafRow : ℕ := 104
/-- Register holding the current column index during leaf reconstruction and checking. -/
abbrev leafColumn : ℕ := 105
/-- Register holding the accumulated numerator sum during leaf reconstruction. -/
abbrev leafSum : ℕ := 106
/-- Register holding the pivot index during leaf reconstruction. -/
abbrev leafPivot : ℕ := 107
/-- Register holding the linear offset in the coefficient table during leaf reconstruction. -/
abbrev leafOffset : ℕ := 108
/-- Register holding the first factor during leaf reconstruction and Gram checking. -/
abbrev leafX : ℕ := 109
/-- Register holding the second factor during leaf reconstruction and Gram checking. -/
abbrev leafY : ℕ := 110
/-- Register holding the candidate row base offset during leaf checks. -/
abbrev leafRowOffset : ℕ := 111
/-- Register holding the partner row base offset during leaf Gram checks. -/
abbrev leafOtherOffset : ℕ := 112
/-- Register holding the Gram entry offset during leaf Gram checks. -/
abbrev leafGramOffset : ℕ := 113
/-- Register holding the coordinate index during leaf inner-product checks. -/
abbrev leafCoordinate : ℕ := 114
/-- Register holding the total cell count of the candidate matrix during leaf checks. -/
abbrev leafCells : ℕ := 115
/-- Register holding the negated entry bound during leaf alphabet and bound checks. -/
abbrev leafNegBound : ℕ := 116

end Reg

/-- The first cell of the copy of the pivot Gram matrix. -/
abbrev pivotGramBase : ℕ := 128

/-- The first cell of the pivot matrix of a leaf. -/
@[expose] def pivotMatrixStart (n : ℕ) : ℕ := pivotGramBase + n * n

/-- The first level of the pivot search stack. -/
@[expose] def pivotStackStart (n : ℕ) : ℕ := 130 + 2 * n * n

/-- The first cell of the elimination arrays. -/
@[expose] def eliminationStart (n : ℕ) : ℕ := 132 + 4 * n * n

/-- The first cell of the candidate matrix of a leaf. -/
@[expose] def candidateStart (t n : ℕ) : ℕ := eliminationStart n + 5 * t * t + 2 * t

/-- The two cells before the first level of the full search stack. -/
@[expose] def fullStackStart (t n : ℕ) : ℕ := candidateStart t n + t * n

/-- An integer operand. -/
abbrev lit := Operand.const

/-- An operand read at a constant memory address. -/
abbrev reg := Operand.memory

/-- An operand read at a constant input address. -/
abbrev inp := Operand.input

/-- An address with one memory cell. -/
abbrev offset (base : ℤ) (x : ℕ) : Address := ⟨base, some x, none⟩

/-- An address with two memory cells. -/
abbrev offsets (base : ℤ) (x y : ℕ) : Address := ⟨base, some x, some y⟩

end HadamardCount.Listing.Machine.Code
