module

public import RFT31NineHeightDefinitions

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Certificate

/-- Use the actual selected shapes. In particular, 25 is the original
zero-based input slot, not a relabelled copy of slot 16. -/
abbrev color (p : Fin 29) (b : Bool) (j : Time) : Nat :=
  (orderThree (shape p).1 b j).val

/-- Direction digit interpreted as a signed exponent, with eight read as minus one. -/
abbrev height (p : Fin 29) (b : Bool) (j : Time) : Int :=
  let d := ((shape p).2 b j).val
  if d = 8 then -1 else (d : Int)

/-- Integer pair representing a linear combination of one and the cube root. -/
abbrev Coefficient := Int × Int

/-- Coordinates in 1, ξ modulo 1+ξ+ξ², and a count of omitted terms. -/
structure LagCoefficients where
  /-- Coefficient multiplying the inverse parameter. -/
  neg : Coefficient
  /-- Constant Laurent coefficient. -/
  zero : Coefficient
  /-- Coefficient multiplying the parameter. -/
  pos : Coefficient
  /-- Number of terms with height difference outside the three central bins. -/
  outside : Nat

/-- Coordinates of a cube-root power for the three colour classes. -/
abbrev colourVector (c : Nat) : Coefficient :=
  if c = 0 then (1, 0) else if c = 1 then (0, 1) else (-1, -1)

/-- Componentwise sum of two coefficient pairs. -/
abbrev addCoefficient (a b : Coefficient) : Coefficient :=
  (a.1 + b.1, a.2 + b.2)

/-- Add a contribution to the matching central bin or count it outside. -/
abbrev insert (d : Int) (v : Coefficient) (a : LagCoefficients) : LagCoefficients :=
  if d = -1 then { a with neg := addCoefficient a.neg v }
  else if d = 0 then { a with zero := addCoefficient a.zero v }
  else if d = 1 then { a with pos := addCoefficient a.pos v }
  else { a with outside := a.outside + 1 }

/-- Each iteration is the actual positive-shift ratio at original time j. -/
abbrev coefficients (p : Fin 29) (b : Bool) (h : Time) : LagCoefficients :=
  (List.range 26).foldl (fun a (n : ℕ) =>
    let j := (n : Time)
    let d := height p b (j + h) - height p b j
    let c := (color p b (j + h) + 2 * color p b j) % 3
    insert d (colourVector c) a) ⟨(0, 0), (0, 0), (0, 0), 0⟩

/-- Periodic sequence of signed lag coefficients for family 17. -/
abbrev beta17 (h : Nat) : Int :=
  match h % 26 with
  | 1 => 3
  | 3 => 3
  | 5 => 3
  | 7 => -3
  | 9 => 3
  | 11 => -3
  | 15 => 3
  | 17 => -3
  | 19 => 3
  | 21 => -3
  | 23 => -3
  | 25 => -3
  | _ => 0

/-- Predicted central coefficients from the shifted signed lag sequence. -/
abbrev expected (b : Bool) (offset h : Nat) : LagCoefficients :=
  let beta := beta17 (h + offset)
  let v := if b then -beta else beta
  ⟨(-v, 0), (if h = 0 then 26 else -1, 0), (v, 0), 0⟩

/-- Half-width leaves keep the closed reduction small; starts are 0 and 13. -/
abbrev actualHalf (p : Fin 29) (b : Bool) (start : Nat) : List LagCoefficients :=
  (List.range 13).map fun j => coefficients p b ((start + j : Nat) : Time)

/-- Predicted coefficient records at thirteen successive lags. -/
abbrev expectedHalf (b : Bool) (offset start : Nat) : List LagCoefficients :=
  (List.range 13).map fun j => expected b offset (start + j)

theorem row17_A_first : actualHalf 16 false 0 = expectedHalf false 0 0 := rfl
theorem row17_A_last : actualHalf 16 false 13 = expectedHalf false 0 13 := rfl
theorem row17_B_first : actualHalf 16 true 0 = expectedHalf true 0 0 := rfl
theorem row17_B_last : actualHalf 16 true 13 = expectedHalf true 0 13 := rfl
theorem row26_A_first : actualHalf 25 false 0 = expectedHalf false 13 0 := rfl
theorem row26_A_last : actualHalf 25 false 13 = expectedHalf false 13 13 := rfl
theorem row26_B_first : actualHalf 25 true 0 = expectedHalf true 13 0 := rfl
theorem row26_B_last : actualHalf 25 true 13 = expectedHalf true 13 13 := rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Certificate
