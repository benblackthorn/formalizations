module

public import RFT31LastStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry

/-- Packed tables. Digit zero is the least significant base-m digit. -/
abbrev digit (m table n : ℕ) := table / m^(n % conductor) % m

/-- Digit of a packed periodic table read as a residue. -/
abbrev read (m table : ℕ) (n : ℕ) := (digit m table n : ZMod m)

/-- Iterated forward differences of packed digits modulo the given modulus. -/
@[expose] def raw (m table : ℕ) : List ℕ → ℕ → ℕ
  | [], n => digit m table n
  | a :: l, n => (raw m table l (n+a) + m - raw m table l n) % m

/-- Boolean conjunction over indices below the bound. -/
@[expose] def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => every f n && f n

/-- Check a predicate on thirty consecutive blocks of 26 indices. -/
abbrev scan (f : ℕ → Bool) := every (fun j => every (fun i => f (26*j+i)) 26) 30

/-- Compare each digit with the iterated differences of a second table. -/
abbrev check (m d e : ℕ) : Bool :=
  scan fun n => digit m d n == raw m e steps n

/-- Check that the base-thirteen digits repeat with period sixty. -/
abbrev sixty (d : ℕ) : Bool :=
  scan fun n => digit 13 d n == digit 13 d (n % 60)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.Carry
