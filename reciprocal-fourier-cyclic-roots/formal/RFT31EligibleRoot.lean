module

public import RFT31EligibleStatement
import RFT31EligibleSelector
import RFT31TernRoot
import RFT31NinthClass
import RFT31NineRotations
import RFT31NineReverse
import RFT31NinePartition
import RFT31OrbitLift

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine

open RigidTrace NinthFibre

theorem source_finite (r : Input) (hr : r ≠ .ternary 9) :
    validAtRoots (entry r) ∧ orbitScreen (entry r) ∧ fixedClass (entry r) := by
  have hi : (index r).val ≠ 9 := fun he => hr ((exception_id r).mp he)
  have hm := same_symm (partition_conforms.1 r)
  have hp := transport (Ternary26.forty_eight (index r) hi).1 ((rotations _ _).mpr hm)
  have hs := screen_move (Ternary26.nonexceptional_screen (index r) hi) hm
  exact ⟨hp, hs, full_class hp hs⟩

theorem all_listed_sources : readerFinite :=
  ⟨partition_conforms, exact_owner, bad_key, source_finite, reaches⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NamedNine
