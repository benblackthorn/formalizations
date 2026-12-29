module

import RFT31MotionMate
import RFT31SpecReadback
public import RFT31T39ReaderAction
public import RFT31T39ReaderSource
public import RFT31MotionRows

public section

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre renaming p17_cube → cubed

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader

open NinthRoster NinthRoster.NinthFibre NinthRoster.LaurentImages T39Word NinthRoster.CyclicFibre

variable {ω u ξ : ℂ} {d : Bool} {x y : Pair} {g : Move}

theorem moveSource (hξ : IsPrimitiveRoot ξ 9) (hg : Valid g)
    (b : Bool) :
    row (act g (key 9) b) ξ =
      sample hg.1.unit (g.shift b) (g.reverse b)
        (source (toggle g.swap b) ((ξ ^ g.phase.val)^3)) := by
  rw [moveRow hξ hg _ _ hg.1.unit hg.1.unit_spec,keySource]

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
  renaming oppositeSwap → toggleMate

theorem samePartner (hξ : IsPrimitiveRoot ξ 9) (hg : Valid g)
    (b : Bool) : row (act g (key 9) (!b)) ξ ∈ mates (row (act g (key 9) b) ξ) := by
  rw [moveSource hξ hg,moveSource hξ hg,toggleMate]
  exact pairedAction _ _ _ _ _ (sourcePair (cubed (phasePrimitive hξ hg)) _)

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader
