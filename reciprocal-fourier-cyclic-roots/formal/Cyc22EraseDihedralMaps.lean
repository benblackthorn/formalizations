module

import Cyc22LiveMove
public import Cyc22EraseDihedralTurn

public section

/- Same-q signed transport on the actual ordered A,V addresses. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Dihedral
open scoped Classical
open RadialBlock

variable {q : ℂ} {A V : Finset G} {h w z y : G → ℂ}

open Cyc22.LengthInterface.Boundary renaming half_compl → other_half

open Cyc22.LengthInterface.Boundary renaming freq_count → reflected_half

theorem paired (line : Lines q A V h w) : Lines q V A w h :=
  ⟨line.2.1,line.1,line.2.2.2,line.2.2.1⟩

theorem swap_valid (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (rad : Radial q A V) : Live q V A ∧ Radial q V A := by
  obtain ⟨h,w,z,line,one,nz⟩ := (rows_iff hq live).mp rad
  have l := paired line
  have ok := at_rows hq live.2.1 live.1 l
  obtain ⟨y,two⟩ := solution hq live.2.1 live.1 l
  refine ⟨ok,(rows_iff hq ok).mpr ⟨w,h,y,l,two,?_⟩⟩
  rw [← dual_value one two]
  exact nz

theorem turn_valid (hq : IsPrimitiveRoot q 22) (live : Live q A V)
    (rad : Radial q A V) : Live q (freqZeros V) Aᶜ ∧ Radial q (freqZeros V) Aᶜ := by
  obtain ⟨h,w,z,line,one,nz⟩ := (rows_iff hq live).mp rad
  have l := turn_lines hq line
  have ok := at_rows hq (reflected_half live.2.1) (other_half live.1) l
  refine ⟨ok,(rows_iff hq ok).mpr
    ⟨reflected q h,wave q w,wave q z,l,turn_heavy hq one,?_⟩⟩
  rw [turn_value hq line.2.1]
  exact neg_ne_zero.mpr nz

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Dihedral
