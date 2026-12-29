module

public import BHT11LevelsStatement
import Mathlib.RingTheory.RootsOfUnity.Complex
import BHT11DirectSpikeEarlier

public section

namespace BHT11Direct.Bridge

private theorem positive_root (q : ℕ) [nz : NeZero q] :
    IsPrimitiveRoot (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))) q := by
  have hn : q ≠ 0 := nz.1
  exact Complex.isPrimitiveRoot_exp q hn

/-- This intermediate comparison is not the printed statement. -/
theorem from_count (q : ℕ) [NeZero q] [Fintype ((ZMod q)ˣ)]
    (M : Fintype.card ((ZMod q)ˣ) = Nat.totient q) :
    BHT11Levels.earlier q :=
  BHT11Direct.SpikeCheck.earlier_of M (positive_root q)

end BHT11Direct.Bridge
