module

import Cyc22EraseBlockFlip
import Cyc22LiveMove
public import Cyc22EraseResidueFactor

public section

/- Derive the four pointwise Marks directly from the original Lines.
   The literal reflected complement is on the frequency side. -/
open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer

open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.RadialBlock
  renaming double_at → twice_at

theorem marks_of_lines (hq : IsPrimitiveRoot q 22)
    (line : Lines q k.val.1 k.val.2 h w) : Marks q k h w := by
  unfold Lines ExactSupport at line
  rcases line with ⟨hh,hw,hfh,hfw⟩
  constructor
  · intro i
    constructor
    · intro zero
      by_contra notin
      exact (hfw i).mpr (Finset.mem_compl.mpr notin) zero
    · intro mem
      by_contra nz
      exact Finset.mem_compl.mp ((hfw i).mp nz) mem
  · intro j
    rw [twice_at hq w j]
    change w (-j) * 22 = 0 ↔ j ∈ freqZeros k.val.2
    rw [in_freqZeros]
    constructor
    · intro zero mem
      exact mul_ne_zero ((hw (-j)).mpr mem) (by norm_num : (22 : ℂ) ≠ 0) zero
    · intro notin
      have zero : w (-j) = 0 := by
        by_contra nz
        exact notin ((hw (-j)).mp nz)
      rw [zero,zero_mul]
  · intro i mem
    by_contra nz
    exact Finset.mem_compl.mp mem ((hh i).mp nz)
  · intro j mem
    have zero : wave q h (-j) = 0 := by
      by_contra nz
      exact Finset.mem_compl.mp mem
        ((in_freqZeros k.val.2 j).mpr (Finset.mem_compl.mp ((hfh (-j)).mp nz)))
    change -(wave q h (-j)) / 22 = 0
    rw [zero,neg_zero,zero_div]

namespace Residue

theorem lines_factor (c : Choice q k h w) (hq : IsPrimitiveRoot q 22)
    (data : radialData q k h w a) (b : charge c ≠ 0) :
    ∃! p : special c →ₐ[ℂ] ℂ, Site c p ∧ ∃ e, Selects p e :=
  marked_factor c (marks_of_lines (k := k) hq data.1) hq data b

end Residue

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
