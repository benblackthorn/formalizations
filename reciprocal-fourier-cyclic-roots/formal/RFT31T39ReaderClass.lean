module

public import RFT31T39ReaderProfile
import RFT31NineRotations
import RFT31NamedRelation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader

open BoundaryFibre NinthRoster NinthRoster.CyclicFibre NinthRoster.NinthFibre
open NinthRoster.RigidTrace NinthRoster.LaurentImages T39Parity T39Channels T39Word

variable {ω u ξ : ℂ} {d : Bool} {x y : Pair} {g : Move}

open NamedNine

theorem exceptionalClass (h : ReaderSame (key 9) y) : fixedClass y := by
  intro z hz b ξ ω hξ hω
  obtain ⟨g,hg,rfl⟩ := (rotations _ _).mp (readerTrans h hz)
  exact movedFixed hξ hω hg b

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Reader
