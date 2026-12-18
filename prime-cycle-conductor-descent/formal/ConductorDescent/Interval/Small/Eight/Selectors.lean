module

public import ConductorDescent.Interval.Small.Nine.Matrix
public import ConductorDescent.Interval.Small.Eight.Words

/-!
# A comparison in two stages
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open NineSites

/-- Sum a function over the eight site indices from zero through seven. -/
@[expose]
def eight (f : ℕ → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

/-- Use one diagonal entry in each position not selected. This keeps
the number of offsets constant. -/
@[expose]
def select (p : ℕ → ℕ → Bool) : ℕ :=
  eight fun i => eight fun j => if p i j then edge i j else edge 0 0

/-- Edges crossing between two halves of the sites. -/
@[expose]
def across (x i j : ℕ) : Bool := x.testBit i != x.testBit j

/-- The shift interchanging the two pairs in each half. -/
@[expose]
def within (x y i j : ℕ) : Bool := !(across x i j) && across y i j

/-- The shift taking the first pair in the first half to the first
pair in the other half. A cyclic return changes the second digit. -/
@[expose]
def bridge (cyc : Bool) (x y i j : ℕ) : Bool :=
  across x i j && (across y i j == (cyc && x.testBit i))

/-- Combine the three edge masks with weights 1, 17 and 127 for the chosen quotient. -/
@[expose]
def selector (cyc : Bool) (x y : ℕ) : ℕ :=
  select (across x) + 17 * select (within x y) + 127 * select (bridge cyc x y)

/-- Centering constant for the sum over pairs crossing between halves. -/
@[expose]
def threshold := 36 * 1073741824 + 28 * digit 0

/-- Centering constant for the weighted sum after refining the halves into pairs. -/
@[expose]
def bound := threshold + 144 * (18 * 1073741824 + 46 * digit 0)

/-- Eight-bit masks selecting four of the seven sites other than zero. -/
@[expose]
def masks : List ℕ :=
  (List.range 256).filter fun x => !(x.testBit 0) && eight (fun i => (x.testBit i).toNat) == 4

/-- For two masks from `masks`, a two-site overlap gives each bit pair twice. -/
@[expose]
def split (x y : ℕ) : Bool :=
  eight (fun i => (x.testBit i && y.testBit i).toNat) == 2

/-- Two-bit fibre index of site i with the bit from x in the higher place. -/
@[expose]
def code (x y i : ℕ) : ℕ := 2 * (x.testBit i).toNat + (y.testBit i).toNat

/-- Check that the three sites of a triangle have different fibre indices. -/
@[expose]
def distinct (a b c : ℕ) : Bool := a != b && a != c && b != c

/-- Check that site one has code zero and each full triangle has three different codes. -/
@[expose]
def spread (x y : ℕ) : Bool :=
  let c := code x y
  c 1 == 0 && distinct (c 2) (c 3) (c 4) && distinct (c 5) (c 6) (c 7)

end ConductorDescent.Interval.Small.EightSites
