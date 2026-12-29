module

public import RFT31NineReaderDefinitions
public import RFT31TernThirdRoot
import RFT31TernReadback
import RFT31JointRoot
import RFT31TriRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26

open RigidTrace

theorem index_small (i : Index) (hi : i.val < 32) :
    key i = ternary ⟨i.val, hi⟩ := by
  unfold key
  rw [dite_eq_left hi]

theorem nonexceptional_screen (i : Index) (hi : i.val ≠ 9) :
    orbitScreen (key i) := by
  by_cases h : i.val < 32
  · rw [index_small i h]
    exact two_screens _ hi
  · exact TripleTrace.raw_screen i (by omega)

/-- Combined scope: 31 listed eligible ternary classes plus all 17
primitive classes. This is not a claim on T39 or the other lengths. -/
theorem forty_eight : coveredNine := by
  intro i hi
  by_cases h : i.val < 32
  · let j : Fin 32 := ⟨i.val, h⟩
    have he : Fin.castAdd 17 j = i := Fin.ext rfl
    have hx := thirty_one j hi
    rw [← he]
    exact ⟨by rw [reader_index]; exact hx.1, hx.2.1⟩
  · exact JointNine.all_primitive i (by omega)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.Ternary26
