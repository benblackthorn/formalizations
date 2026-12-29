module

public section

/-! Inert data types for the exact pivot certificate in Proposition 7. Numeric fields alone
do not prove any check. Validate bounds, uniqueness and full column coverage
before building any Fin-indexed map. No modulo reduction of an index. -/
namespace Butson.EightGap.SixPivotData
/-- A sparse matrix entry with integral coefficients in the eighth-root power basis. -/
structure Entry where
  /-- Zero-based row in the local numerator matrix. -/
  i : Nat
  /-- Zero-based column in the local numerator matrix. -/
  j : Nat
  /-- Constant term of the entry. -/
  c0 : Int
  /-- Coefficient of the primitive eighth root. -/
  c1 : Int
  /-- Coefficient of the square of the primitive eighth root. -/
  c2 : Int
  /-- Coefficient of the cube of the primitive eighth root. -/
  c3 : Int
/-- Dimensions, ordered pivot indices and sparse numerator matrices for one signed system. -/
structure Data where
  /-- Total number of equations before selecting rows. -/
  rows : Nat
  /-- Total number of phase variables. -/
  cols : Nat
  /-- Number of proposed pivot columns. -/
  rank : Nat
  /-- Number of proposed free columns. -/
  nullity : Nat
  /-- Common scaling factor for both numerator matrices. -/
  denominator : Nat
  /-- Selected equation rows in pivot order. -/
  rowP : Array Nat
  /-- Selected variable columns in pivot order. -/
  colP : Array Nat
  /-- Remaining variable columns in the order of the free coordinates. -/
  free : Array Nat
  /-- Sparse numerator of the inverse of the proposed pivot submatrix. -/
  inverseNumerator : Array Entry
  /-- Sparse numerator of the coefficients expressing free columns through pivots. -/
  schurNumerator : Array Entry
end Butson.EightGap.SixPivotData
