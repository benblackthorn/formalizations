module

public import RFT31SpecReadback
public import RFT31NinthRows
public import RFT31CyclicOriginal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

open RigidTrace CyclicFibre

variable {ξ ω : ℂ}

theorem p17_pair (a : Phase) : validAtRoots (p17Word a) := by
  intro ξ hξ h hh
  rw [← row_period _ hξ, ← row_period _ hξ, p17_read a false hξ, p17_read a true hξ]
  exact (literal_mate false (p17_cube hξ) (p17_one a hξ)).2.2.2 h hh

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
