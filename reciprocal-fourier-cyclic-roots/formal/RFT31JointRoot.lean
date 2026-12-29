module

public import RFT31NineReaderDefinitions
public import RFT31JointStatement
import RFT31JointBanks
import RFT31JointReflect
import RFT31SpecReader
import RFT31SpecGuards
import RFT31NinthClass
import RFT31NinthLags
import RFT31TriRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

open NinthFibre

theorem physical32 : validAtRoots (key 32) := by
  have hp : validAtRoots (entry (.circle 16 0)) := p17_pair (exponent 0)
  exact transport hp (p17_move 0).2.1

theorem actual_pairs (i : Index) (hi : 32 ≤ i.val) : validAtRoots (key i) := by
  by_cases h : i.val = 32
  · have he : i = 32 := Fin.ext h
    rw [he]
    exact physical32
  by_cases k : i.val = 48
  · have he : i = 48 := Fin.ext k
    rw [he]
    exact rigid_pair
  exact sound (certified i (by omega) (by omega))

/-- Both physical shores and the opposite reciprocal fibres; the stronger
individual screen comes from the separate 36-conjugate trace theorem. -/
theorem all_primitive : primitivePairs := by
  intro i hi
  have hp := actual_pairs i hi
  exact ⟨hp, full_class hp (TripleTrace.raw_screen i hi)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine
