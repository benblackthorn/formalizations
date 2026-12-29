module

public import RFT31NinthRows
public import RFT31NinthTransport
import RFT31OrbitLift
import RFT31NineRotations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

open BoundaryFibre CyclicFibre RigidTrace

variable {ξ ω : ℂ} {x y : Pair}

theorem fixed_of_both (hp : validAtRoots x) (hs : orbitScreen x)
    (b : Bool) (hξ : IsPrimitiveRoot ξ 9) (hω : IsPrimitiveRoot ω 26) :
    fixedRow x b ξ ω := by
  have hm := original_mate hp b hξ
  have hf := finite_of_passes (w := energy (x (!b)) ξ ω) hω (hs (!b) _ _ hξ hω).2
  have he := mate_iff hω hm.1 (row_profile _ hξ hω)
  exact ⟨row_zero _ _, row_torsion _ hξ, hm, hf, he, finite_mates hf he⟩

theorem full_class (hp : validAtRoots x) (hs : orbitScreen x) : fixedClass x := by
  intro y hy b ξ ω hξ hω
  exact fixed_of_both (transport hp hy) (screen_move hs ((rotations _ _).mp hy)) b hξ hω

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
