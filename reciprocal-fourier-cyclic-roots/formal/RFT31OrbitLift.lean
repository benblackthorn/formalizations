module

public import RFT31OrbitStatement
public import RFT31OrbitSpectrum
import RFT31NineCompose
import RFT31NineReverse
import RFT31RigidStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace

theorem screen_move {x y : Pair} (hx : orbitScreen x) (h : Same x y) :
    orbitScreen y := by
  obtain ⟨g, hg, rfl⟩ := h
  intro b ξ ω hξ hω
  let a := toggle g.swap b
  let s := orient (g.reverse b) g.phase
  let u := orient (g.reverse b) g.time
  have hs : IsUnit s := orient_unit _ hg.2
  have hu : IsUnit u := orient_unit _ hg.1
  change twoTests (energy (recode (x a) s u (g.shift b)) ξ ω)
  rw [both_roots _ hξ hω hs hu]
  exact hx a _ _ (scaled_root hξ hs) (scaled_root hω (unit_inverse hu))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.RigidTrace
