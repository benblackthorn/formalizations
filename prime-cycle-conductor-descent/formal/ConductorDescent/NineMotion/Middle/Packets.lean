module

public import ConductorDescent.NineMotion.Middle.Suggest
public import ConductorDescent.NineMotion.Middle.Starter
public import ConductorDescent.NineMotion.Middle.Products

/-!
# Reading certificates for intervals

The first field holds the key and two multipliers. The second
is the upper endpoint. The next two carry five multipliers each.
The last has two multipliers and the signed constant, stored
with a bias. All fields have 48 bits.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Panel

open Lanes OddCatalog Search

/-- Bits reserved for one row of a packed column. -/
@[expose] def width := 48

/-- Number of possible words of fourteen base-eight digits. -/
@[expose] def limit := 2^42

section

variable (z : Packet)

/-- Number of intervals encoded by the packet. -/
@[expose] def rows := z.1
/-- Skew keys and the last two multipliers for each interval. -/
@[expose] def keys := z.2.1
/-- Packed right endpoints. -/
@[expose] def ends := z.2.2.1
/-- Singletons left for individual comparison with the catalogue. -/
@[expose] def rest := z.2.2.2.2.2.2

/-- Read the 28-bit skew key at a given row. -/
@[expose] def keyAt := Scan.item width (keys z)
/-- Read the inclusive right endpoint at a given row. -/
@[expose] def right := cell width (ends z) 42

/-- Packed column and bit offset for multiplier j. -/
@[expose] def weights (j : ℕ) :=
  let bank := if j < 5 then z.2.2.2.1 else if j < 10 then z.2.2.2.2.1
              else if j < 12 then z.2.2.2.2.2.1 else keys z
  let pos := if j < 12 then 9*(j%5) else 28+9*(j-12)
  (bank,pos)

/-- The jth multiplier in each row, stored in nine bits. -/
@[expose] def factor (j : ℕ) := small (fun i =>
  cut (rows z) width (weights z i).1 (weights z i).2 9) j

/-- Decode the signed constant by removing the bias in each field. -/
@[expose] def level : ℤ :=
  (cut (rows z) width z.2.2.2.2.2.1 18 26 : ℤ) - (2:ℤ)^25*stripe (rows z) width

/-- Coefficient of coordinate i after subtracting the constant term. -/
@[expose] def rateColumn (i : ℕ) : ℤ := small (fun r =>
  addUp (fun j => sym (lag j) r * factor z j) 14 - level z) i

/-- Contribution of the constant, with factor 60 when nonnegative and 45 otherwise. -/
@[expose] def freeCost : ℤ :=
  45*level z + 15*gated (rows z) width (signs (rows z) width (level z)) (level z)

/-- Weighted sum of the fourteen skew costs after subtracting 10120 from each. -/
@[expose] def demanded : ℤ := addUp (fun j =>
  scale (rows z) width
    (Scan.costs (rows z) width (keys z) j - 10120*stripe (rows z) width) (factor z j) 9) 14

/-- The low 42 bits of each endpoint field. -/
@[expose] def upper := cut (rows z) width (ends z) 0 42

/-- Supply the first lower endpoint and use one plus the preceding
upper endpoint, modulo 2^42, for all later entries. -/
@[expose] def lower (first : ℕ) :=
  cut (rows z) width ((cut (rows z) width (ends z <<< width) 0 42) +
    (first+limit-1)%limit + stripe (rows z) width)
    0 42

/-- Bit offset of coordinate i in the 42-bit word. -/
@[expose] def shift (i : ℕ) := (13-i)*3

/-- Mark the intervals whose endpoints have the same prefix above digit i. -/
@[expose] def same (first i : ℕ) :=
  let pos := shift i+3
  signs (rows z) width ((cut (rows z) width (lower z first) pos (42-pos) : ℤ) -
    cut (rows z) width (upper z) pos (42-pos))

/-- Choose the digit bound that maximizes its contribution in each interval. -/
@[expose] def pick (first i : ℕ) : ℤ :=
  let n := rows z
  let p := signs n width (rateColumn z i)
  let a : ℤ := cut n width (lower z first) (shift i) 3
  let b : ℤ := cut n width (upper z) (shift i) 3
  let wide := 7*(p : ℤ)
  let tight := a + gated n width p (b-a)
  wide + gated n width (same z first i) (tight-wide)

/-- With a fixed prefix, take the relevant endpoint digit.
When the prefix changes the entire digit range is allowed. -/
@[expose] def available (first : ℕ) : ℤ := freeCost z + addUp (fun i =>
  scale (rows z) width (rateColumn z i)
    (Scan.sizes (rows z) width (keys z) i + 2*pick z first i).toNat 5) 14

/-- Set bits indicate the intervals the inequality has not ruled out. -/
@[expose] def pending (first : ℕ) : ℕ :=
  signs (rows z) width (available z first - demanded z)

end

end ConductorDescent.NineMotion.Middle.Panel
