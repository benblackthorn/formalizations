module

public import RFT31T39Readback
public import RFT31OrbitSpectrum
public import RFT31NinthTransport
import RFT31NineReverse
import RFT31NineRotations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.T39Graph

open CyclicFibre NinthFibre RigidTrace
open CongruenceTorus (profile connected torsion)
open CongruenceTorus.Indexed (mateFibre fixedOrder controlled opposite)

variable {ξ ω : ℂ} {x y : Pair}

theorem move_values (ht : twoValues x) (hm : ReaderSame x y) : twoValues y := by
  obtain ⟨g, hg, rfl⟩ := (rotations x y).mp hm
  intro b ξ ω hξ hω
  let a := toggle g.swap b
  let s := orient (g.reverse b) g.phase
  let u := orient (g.reverse b) g.time
  have hs : IsUnit s := orient_unit _ hg.2
  have hu : IsUnit u := orient_unit _ hg.1
  let v := recode (x a) s u (g.shift b)
  change energy v ξ ω 0 = 1 ∧ energy v ξ ω 13 = 27
  dsimp only [v]
  rw [both_roots _ hξ hω hs hu]
  exact ht a _ _ (scaled_root hξ hs) (scaled_root hω (unit_inverse hu))

theorem class_at (hv : validAtRoots x) (ht : twoValues x) (hm : ReaderSame x y) :
    ninthAt y :=
  on_ninth (transport hv hm) (move_values ht hm)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.T39Graph
