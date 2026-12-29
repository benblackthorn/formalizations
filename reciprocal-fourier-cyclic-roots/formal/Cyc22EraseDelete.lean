module

public import Cyc22EraseBlock
public import Cyc22EraseParallel

public section

/- The time support is Aᶜ, not V. Only the surviving time
   label L is deleted. B is literally freqZeros V throughout. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

theorem Germ.target_zero (m : Germ R q k h w) (j : G)
    (hj : j ∈ B q k) : fwd q (wave q w) j = 0 := by
  rw [m.reference]
  exact (m.freqSet j).mpr hj

end Cyc22.LengthInterface.Erasure.Moving
end
