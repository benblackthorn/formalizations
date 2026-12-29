module

public import RFT31PacketLiteral

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29

/-- Digit sequence with the first entry removed. -/
abbrev tail (f : ℕ → ℕ) (j : ℕ) : ℕ := f (j+1)
/-- Pointwise sum of two multiplicity functions. -/
abbrev plus (f g : ℕ → ℕ) (j : ℕ) : ℕ := f j + g j
/-- Unit contribution to a single bin. -/
abbrev single (k j : ℕ) : ℕ := if j = k then 1 else 0

/-- One digit for each pair (height difference shifted by two, cubic phase). -/
abbrev bin (p h j : ℕ) : ℕ :=
  let k := (j+h) % 26
  3 * (liftHeight p k + 2 - liftHeight p j) + (tone p k + 3 - tone p j) % 3

/-- Encode the initial digits in base 64 with the first digit least significant. -/
@[expose] def code : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | b+1, f => f 0 + 64 * code b (tail f)

/-- Sum powers of 64 to pack the initial multiplicities. -/
@[expose] def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => pack f m + 64 ^ f m

/-- Terms at bin 6 represent the integer +2 at height difference 0. -/
abbrev joint (w : ℕ × ℕ) (h : ℕ) : ℕ :=
  pack (bin w.1 h) 26 + pack (bin w.2 h) 26 + 64^6 + 64^6

/-- First digit of the containing triple in the packed sum. -/
abbrev repeatFirst (N j : ℕ) : ℕ := N / 64 ^ (3 * (j/3)) % 64

/-- Compare fifteen packed digits with the values repeated within each triple. -/
abbrev checks (w : ℕ × ℕ) (h : ℕ) : Bool :=
  let N := joint w h
  N == code 15 (repeatFirst N)

/-- Check the packed identity at every positive lag through the specified bound. -/
@[expose] def through (w : ℕ × ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => checks w (m+1) && through w m

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29
