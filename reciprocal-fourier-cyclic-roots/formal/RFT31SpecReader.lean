module

public import RFT31NineReaderDefinitions
import RFT31NineCircleCases16
import RFT31NineRotations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

theorem p17_move (u : Fin 6) :
    index (.circle 16 u) = 32 ∧ ReaderSame (entry (.circle 16 u)) (key 32) ∧
      (∀ b, Primitive (entry (.circle 16 u) b)) := by
  have hm := Circle.sound 16 u (Circle.row16 u)
  refine ⟨rfl, (rotations _ _).mpr ?_, hm.2⟩
  exact ⟨Circle.move 16 u, hm.1.1, hm.1.2⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
