module

public import RFT31ChannelsStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Word

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre T39Parity T39Orbit T39Channels

/-- K9 = T39. The two original exponents in μ9 are 3 times these digits. -/
@[expose] def digit (d : Bool) (j : Time) : ℕ :=
  match j.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => if d then 1 else 0
  | 7 => if d then 2 else 0
  | 8 => if d then 1 else 2
  | 9 => if d then 2 else 1
  | 10 => if d then 2 else 1
  | 11 => if d then 1 else 2
  | 12 => 1
  | 13 => 2
  | 14 => 2
  | 15 => 1
  | 16 => if d then 0 else 2
  | 17 => if d then 0 else 1
  | 18 => if d then 1 else 0
  | 19 => if d then 2 else 0
  | 20 => if d then 0 else 2
  | 21 => if d then 0 else 1
  | 22 => if d then 1 else 2
  | 23 => if d then 2 else 1
  | 24 => 2
  | 25 => 1
  | _ => 0

/-- Ternary word read as powers of the chosen root. -/
noncomputable abbrev source (d : Bool) (u : ℂ) (j : Time) := u ^ digit d j

/-- Cyclic difference of two ternary digits reduced modulo three. -/
abbrev shift (d : Bool) (h j : Time) := (digit d (j+h) + 3 - digit d j) % 3

/-- Constant coefficient of a reduced cube-root power. -/
abbrev term₀ (n : ℕ) : ℤ := if n = 0 then 1 else if n = 1 then 0 else -1
/-- Linear coefficient of a reduced cube-root power. -/
abbrev term₁ (n : ℕ) : ℤ := if n = 0 then 0 else if n = 1 then 1 else -1

/-- Two integer coefficient sums of the lag of the ternary word. -/
abbrev parts (d : Bool) (h : Time) : ℤ × ℤ :=
  (∑ j : Time, term₀ (shift d h j), ∑ j : Time, term₁ (shift d h j))

/-- Even and odd lift coefficients agree with both lag tables. -/
abbrev phaseTest (d : Bool) (i : R) : Prop :=
  parts d (base i) = (evenLag d i,0) ∧ parts d (alt i) = (oddReal d i,oddImag d i)

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Word
