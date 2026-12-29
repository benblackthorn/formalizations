module

import Cyc22EraseNeighbourMasks
import Cyc22LiveMove
public import Cyc22EraseDihedralPair

public section

/- Same-q signed transport on the actual ordered A,V addresses. -/
open Cyc22.LengthInterface.Boundary renaming frequency_reverse → undo

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Dihedral
open scoped Classical
open RadialBlock

variable {q : ℂ} {A V : Finset G} {h w z y : G → ℂ}

theorem back (hq : IsPrimitiveRoot q 22) (h : G → ℂ) :
    wave q (reflected q h) = h := by
  rw [← wave_read,wave_inverse hq]

theorem normalize (hq : IsPrimitiveRoot q 22) (h : G → ℂ) (j : G) :
    reflected q h j * 22 = wave q h (-j) := by
  have e := double_at hq (reflected q h) (-j)
  rw [back hq,neg_neg] at e
  exact e.symm

theorem turn_lines (hq : IsPrimitiveRoot q 22) (line : Lines q A V h w) :
    Lines q (freqZeros V) Aᶜ (reflected q h) (wave q w) := by
  apply to_euler hq
  rw [undo]
  exact line

theorem turn_heavy (hq : IsPrimitiveRoot q 22) (one : Heavy q A V h z) :
    Heavy q (freqZeros V) Aᶜ (reflected q h) (wave q z) := by
  constructor
  · intro j hj
    have mem : -j ∈ Vᶜ := Finset.mem_compl.mpr ((Finset.mem_filter.mp hj).2)
    rw [double_at hq,mul_comm (z (-j)),← mul_assoc,normalize hq]
    exact one.2 (-j) mem
  · rw [compl_compl,back hq]
    exact one.1

theorem turn_value (hq : IsPrimitiveRoot q 22) (sw : ExactSupport w V) (A : Finset G)
    (z : G → ℂ) :
    Pin.value q (freqZeros V) Aᶜ (wave q w) (wave q z) = -Pin.value q A V w z := by
  unfold Pin.value
  rw [light_sum hq sw]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Dihedral
end
