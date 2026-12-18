module

public import ConductorDescent.NineMotion.Unequal.Digits
public import ConductorDescent.Applications.TripleProposal

/-!
# Testing one page of large products

At a lag with positive multiplicity the two products together
must supply at least five positions. Above five they must supply
at least ten. Thus a large product is charged once for each
occupied lag and once more for each multiplicity above five.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open OddCatalog Pentagon.Binary Plane

-- Columns in base 2⁸¹⁹².
export Packed (Bank)

/-- The three membership fields, starting with the second factor. -/
@[expose]
def field (P : Bank) (a j : ℕ) : ℕ :=
  small (fun k => Triples.proposedColumn P (a+k)) j

/-- Contributions to the difference count at t. -/
@[expose]
def cells (U V : ℕ → ℕ) (t : ℕ) : List ℕ :=
  (List.range 29).map fun j => U ((j+t)%29) &&& V j

/-- Rows with multiplicity above r at lag t. -/
@[expose]
def above (U V : ℕ → ℕ) (r t : ℕ) : ℕ :=
  gt (binary (cells U V t)) (fill r) 5

/-- One charge for positive multiplicity and a second charge above five. -/
@[expose]
def load (P : Bank) : List ℕ :=
  let U := field P 29
  let V := field P 0
  (List.range 29).map (above U V 0) ++ (List.range 29).map (above U V 5)

/-- Compare the number of charges with the budget. -/
@[expose]
def exceeds (P : Bank) (t : ℕ) := gt (binary (load P)) (fill t) 6

/-- Size of the specified membership field. -/
@[expose]
def size (P : Bank) (a r : ℕ) := walk 30 (field P a) (fun _ => 1) 29 r

/-- Rows meeting the mass bound. The limit is 23 with nine sites and 25 with ten. -/
@[expose]
def keep (P : Bank) (n : ℕ) : ℕ :=
  outside n (exceeds P 25 ||| (size P 0 9 &&& exceeds P 23))

/-- Primary ordering by mass test, then the three membership fields. -/
@[expose]
def key (P : Bank) (n j : ℕ) : ℕ :=
  if j < 29 then field P 0 j else if j < 58 then field P 29 (j-29) else
    if j < 87 then field P 58 (j-58) else outside n (keep P n)

/-- At least one of the chosen holes is an occupied lag. -/
@[expose]
def conflict (P : Bank) :=
  anyBit (fun j => field P 58 j &&& above (field P 29) (field P 0) 0 j) 29

/-- The ten-site mask can be made smaller by a dilation. -/
@[expose]
def reducibleMask (P : Bank) :=
  let U := field P 29
  anyBit (fun k => gt U (fun j => U (((k+1)*j)%29)) 29) 28

/-- Check sizes, normalization and missing lags. -/
@[expose]
def data (P : Bank) (n : ℕ) : Bool :=
  let m := 2 ^ n - 1
  size P 29 10 == m &&
    ((size P 0 9 &&& size P 58 5) ||| (size P 0 10 &&& size P 58 4)) == m &&
    (walk 29 (field P 29) id 29 0 &&& m) == m &&
    (walk 29 (field P 58) id 29 0 &&& m) == m &&
    reducibleMask P == 0 && conflict P == 0

/-- Check the inclusive range of hole indices and the strict ordering. -/
@[expose]
def order (P : Bank) (n l h : ℕ) : Bool :=
  let H := field P 58
  ((gt (fill l) H 29 ||| gt H (fill h) 29) &&& (2 ^ n - 1)) == 0 &&
    gt (fun j => key P n j >>> 1) (key P n) 88 == 2 ^ (n-1) - 1

/-- All checks for one page. -/
@[expose]
def checked (P : Bank) (n k l h : ℕ) : Bool :=
  n ≤ width && k ≤ n && h < 2 ^ 29 && l ≤ h &&
    data P n && keep P n == 2 ^ k - 1 && order P n l h

end ConductorDescent.NineMotion.Unequal
