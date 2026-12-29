module

public import RFT31PacketOccur
public import RFT31SlotStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open AnchorSlot

/-- Histogram of the 26 bin labels at lag thirteen. -/
abbrev digits (p : ℕ) := counts (bin p 13) 26

/-- Reduce u² to −1−u. -/
abbrev coeff (p k : ℕ) : ℤ × ℤ :=
  ((digits p (3*k) : ℤ) - digits p (3*k+2),
   (digits p (3*k+1) : ℤ) - digits p (3*k+2))

/-- Coefficient pair of a cube reduced using the cube-root relation. -/
abbrev cube (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1^3 - 3*x.1*x.2^2 + x.2^3, 3*x.1^2*x.2 - 3*x.1*x.2^2)

/-- Coefficients 1 and 3 are the harmonics −1 and +1 after clearing. -/
abbrev halfGuard (p : ℕ) : Bool :=
  (coeff p 2 == (-1, 0)) &&
    (((cube (coeff p 1)).1 + (cube (coeff p 3)).1 == 0) &&
      ((cube (coeff p 1)).2 + (cube (coeff p 3)).2 == 0))

/-- Half-period test on both words of the selected pair. -/
abbrev both (i : Fin 29) := halfGuard (word i false) && halfGuard (word i true)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
