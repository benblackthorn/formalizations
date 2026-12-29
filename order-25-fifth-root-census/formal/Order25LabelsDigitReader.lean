module

public import Order25LabelsSixStatement
public import Order25LabelsGuard
public import Mathlib.Data.Fintype.Prod

public section

/- Two probes choose a candidate. Neither procedure takes an index
   as input. They do not authenticate a file or its external slot IDs. -/
namespace LegendrePairs.QuinticTranslation.DigitSix

/-- The field of five elements in which the exponent tests take place. -/
abbrev F := LegendrePairs.QuinticTranslation.LabelGuard.Five
/-- A pair of residues labels one row or column of an order-25 table. -/
abbrev Point := F × F
/-- Tables of natural numbers before the range check on exponent digits. -/
abbrev Raw := Point → Point → ℕ
/-- A relabelling of the 25 row or column sites. -/
abbrev Axis := Equiv.Perm Point
/-- The zero site used to dephase both axes. -/
abbrev o : Point := (0,0)
/-- The site (1,0) used in the two tests for a representative. -/
abbrev u : Point := (1,0)
/-- The site (2,0) paired with (1,0) in each orientation of the test. -/
abbrev v : Point := (2,0)

export LegendrePairs.Order25.FifthCensus.SixTables (code member)

/-- Every exponent is a natural number from zero through four. -/
abbrev legal (A : Raw) := ∀ i j, A i j < 5

/-- Reduce one natural entry modulo five to get its field exponent. -/
@[expose]
def digits (A : Raw) (i j : Point) : F := (A i j : F)

/-- Dephase at the origin after applying the two specified site permutations. -/
@[expose]
def corner (A : Raw) (R S : Axis) (i j : Point) : F :=
  digits A (R i) (S j) - digits A (R i) (S o) -
  digits A (R o) (S j) + digits A (R o) (S o)

/-- Read the two dephased entries at the ordered pair of test sites and its reverse. -/
@[expose]
def probes (A : Raw) (R S : Axis) : F × F :=
  (corner A R S u v,corner A R S v u)

/-- Match the two test values to a candidate among the six Fourier spectrum representatives. -/
@[expose]
def choose (p : F × F) : Option (Fin 6) :=
  if p=(0,0) then some 0 else if p=(4,4) then some 1 else
  if p=(3,3) then some 2 else if p=(4,3) then some 3 else
  if p=(3,4) then some 4 else if p=(2,2) then some 5 else none

/-- An interior site distinct from both entries used to choose the representative. -/
abbrev other (i j : Point) :=
  i ≠ o ∧ j ≠ o ∧ (i,j) ≠ (u,v) ∧ (i,j) ≠ (v,u)

/-- All remaining interior entries agree with the candidate after dephasing. -/
abbrev rest (A : Raw) (R S : Axis) (n : Fin 6) :=
  ∀ i j, other i j → corner A R S i j = member n i j

/-- Retain a proposed index only when every remaining interior entry agrees. -/
@[expose]
def finish (A : Raw) (R S : Axis) : Option (Fin 6) → Option (Fin 6)
  | none => none
  | some n => if rest A R S n then some n else none

/-- Check the exponent range and compare the permuted, dephased table with the candidate. -/
@[expose]
def scan (A : Raw) (R S : Axis) : Option (Fin 6) :=
  if legal A then finish A R S (choose (probes A R S)) else none

/-- Both the row and the column at the origin contain only zero digits. -/
abbrev border (A : Raw) := (∀ i, A i o = 0) ∧ (∀ j, j ≠ o → A o j = 0)

/-- Recognize a dephased representative in its original order with no site permutations. -/
@[expose]
def literal (A : Raw) : Option (Fin 6) :=
  if border A then scan A (Equiv.refl Point) (Equiv.refl Point) else none

/-- Read the least nonnegative exponents of the indexed representative. -/
@[expose]
def original (n : Fin 6) : Raw := fun i j => (member n i j).val

end LegendrePairs.QuinticTranslation.DigitSix
