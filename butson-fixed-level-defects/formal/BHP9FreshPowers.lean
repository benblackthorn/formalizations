module

public import BHP9FreshLetter

public section

namespace BHP9.Fresh.Scan
open Orbit

/-- Representative rows of the square of the unnormalized original generator. -/
@[expose] def sqTab : Bank :=
  fun a => match a.val with
  | 0 => tab6
      (s6 ⟨8,0,0,0⟩ ⟨8,-8,0,4⟩ ⟨4,2,2,2⟩ ⟨4,2,2,2⟩ ⟨6,2,-2,-4⟩ ⟨6,2,-2,-4⟩)
      (s6 ⟨8,8,0,-4⟩ ⟨-4,0,0,0⟩ ⟨0,-2,-2,-2⟩ ⟨0,-2,-2,-2⟩ ⟨-2,-2,2,4⟩ ⟨-2,-2,2,4⟩)
      (s6 ⟨6,-2,-2,4⟩ ⟨-2,2,2,-4⟩ ⟨8,0,0,0⟩ ⟨-4,0,0,0⟩ ⟨-4,4,0,-2⟩ ⟨-4,-4,0,2⟩)
      (s6 ⟨6,-2,-2,4⟩ ⟨-2,2,2,-4⟩ ⟨-4,0,0,0⟩ ⟨8,0,0,0⟩ ⟨-4,-4,0,2⟩ ⟨-4,4,0,-2⟩)
      (s6 ⟨4,-2,2,-2⟩ ⟨0,2,-2,2⟩ ⟨-4,-4,0,2⟩ ⟨-4,4,0,-2⟩ ⟨8,0,0,0⟩ ⟨-4,0,0,0⟩)
      (s6 ⟨4,-2,2,-2⟩ ⟨0,2,-2,2⟩ ⟨-4,4,0,-2⟩ ⟨-4,-4,0,2⟩ ⟨-4,0,0,0⟩ ⟨8,0,0,0⟩)
  | 1 => tab6
      (s6 ⟨8,-8,0,4⟩ ⟨0,0,0,0⟩ ⟨8,2,-2,-2⟩ ⟨8,2,-2,-2⟩ ⟨6,2,2,0⟩ ⟨6,2,2,0⟩)
      (s6 ⟨4,0,0,0⟩ ⟨8,8,0,-4⟩ ⟨-4,-2,2,2⟩ ⟨-4,-2,2,2⟩ ⟨-2,-2,-2,0⟩ ⟨-2,-2,-2,0⟩)
      (s6 ⟨-2,2,-2,0⟩ ⟨6,-2,2,0⟩ ⟨-4,0,0,0⟩ ⟨8,0,0,0⟩ ⟨-6,0,0,0⟩ ⟨-2,0,0,0⟩)
      (s6 ⟨-2,2,-2,0⟩ ⟨6,-2,2,0⟩ ⟨8,0,0,0⟩ ⟨-4,0,0,0⟩ ⟨-2,0,0,0⟩ ⟨-6,0,0,0⟩)
      (s6 ⟨-4,2,2,-2⟩ ⟨8,-2,-2,2⟩ ⟨-2,0,0,0⟩ ⟨-6,0,0,0⟩ ⟨-4,0,0,0⟩ ⟨8,0,0,0⟩)
      (s6 ⟨-4,2,2,-2⟩ ⟨8,-2,-2,2⟩ ⟨-6,0,0,0⟩ ⟨-2,0,0,0⟩ ⟨8,0,0,0⟩ ⟨-4,0,0,0⟩)
  | 2 => tab6
      (s6 ⟨4,2,2,2⟩ ⟨8,2,-2,-2⟩ ⟨12,0,0,0⟩ ⟨4,-4,0,0⟩ ⟨6,0,-4,2⟩ ⟨2,0,4,-2⟩)
      (s6 ⟨-4,-2,2,2⟩ ⟨0,-2,-2,-2⟩ ⟨4,4,0,0⟩ ⟨0,0,0,0⟩ ⟨-4,-8,0,4⟩ ⟨4,8,0,-4⟩)
      (s6 ⟨-8,0,0,0⟩ ⟨0,0,0,4⟩ ⟨4,-2,2,-2⟩ ⟨-4,2,2,-2⟩ ⟨4,4,-2,-4⟩ ⟨4,-4,-2,4⟩)
      (s6 ⟨0,0,0,-4⟩ ⟨-8,0,0,0⟩ ⟨8,-2,-2,2⟩ ⟨0,2,-2,2⟩ ⟨0,0,6,0⟩ ⟨0,0,-2,0⟩)
      (s6 ⟨4,4,-2,-4⟩ ⟨0,0,-2,0⟩ ⟨2,0,4,2⟩ ⟨4,-8,0,4⟩ ⟨-4,4,0,-2⟩ ⟨-6,0,0,0⟩)
      (s6 ⟨4,-4,-2,4⟩ ⟨0,0,6,0⟩ ⟨6,0,-4,-2⟩ ⟨-4,8,0,-4⟩ ⟨-2,0,0,0⟩ ⟨-4,-4,0,2⟩)
  | _ => tab6
      (s6 ⟨6,-2,-2,4⟩ ⟨-2,2,-2,0⟩ ⟨-8,0,0,0⟩ ⟨0,0,0,-4⟩ ⟨2,-4,2,0⟩ ⟨2,4,2,0⟩)
      (s6 ⟨6,-2,2,0⟩ ⟨-2,2,2,-4⟩ ⟨0,0,0,4⟩ ⟨-8,0,0,0⟩ ⟨-2,0,2,0⟩ ⟨6,0,-6,0⟩)
      (s6 ⟨12,0,0,0⟩ ⟨4,-4,0,4⟩ ⟨6,2,-2,-4⟩ ⟨6,2,2,0⟩ ⟨6,0,-4,2⟩ ⟨2,0,4,-2⟩)
      (s6 ⟨4,4,0,-4⟩ ⟨0,0,0,0⟩ ⟨-2,-2,-2,0⟩ ⟨-2,-2,2,4⟩ ⟨4,8,0,-4⟩ ⟨-4,-8,0,4⟩)
      (s6 ⟨2,0,4,2⟩ ⟨-4,8,0,-4⟩ ⟨2,-4,2,0⟩ ⟨6,0,-6,0⟩ ⟨-4,-4,0,2⟩ ⟨-2,0,0,0⟩)
      (s6 ⟨6,0,-4,-2⟩ ⟨4,-8,0,4⟩ ⟨2,4,2,0⟩ ⟨-2,0,2,0⟩ ⟨-6,0,0,0⟩ ⟨-4,4,0,-2⟩)

/-- Representative rows of the fourth power of the unnormalized original generator. -/
@[expose] def fourTab : Bank :=
  fun a => match a.val with
  | 0 => tab6
      (s6 ⟨912,0,0,0⟩ ⟨0,256,0,-128⟩ ⟨104,-64,-16,8⟩ ⟨104,-64,-16,8⟩ ⟨88,-64,16,56⟩ ⟨88,-64,16,56⟩)
      (s6 ⟨0,-256,0,128⟩ ⟨384,0,0,0⟩ ⟨-104,64,16,-8⟩ ⟨-104,64,16,-8⟩ ⟨-88,64,-16,-56⟩
        ⟨-88,64,-16,-56⟩)
      (s6 ⟨88,64,16,-56⟩ ⟨-88,-64,-16,56⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,256,0,-128⟩ ⟨0,-256,0,128⟩)
      (s6 ⟨88,64,16,-56⟩ ⟨-88,-64,-16,56⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,-256,0,128⟩ ⟨0,256,0,-128⟩)
      (s6 ⟨104,64,-16,-8⟩ ⟨-104,-64,16,8⟩ ⟨0,-256,0,128⟩ ⟨0,256,0,-128⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩)
      (s6 ⟨104,64,-16,-8⟩ ⟨-104,-64,16,8⟩ ⟨0,256,0,-128⟩ ⟨0,-256,0,128⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩)
  | 1 => tab6
      (s6 ⟨0,256,0,-128⟩ ⟨1168,0,0,0⟩ ⟨24,-64,16,40⟩ ⟨24,-64,16,40⟩ ⟨40,-64,-16,24⟩ ⟨40,-64,-16,24⟩)
      (s6 ⟨128,0,0,0⟩ ⟨0,-256,0,128⟩ ⟨-24,64,-16,-40⟩ ⟨-24,64,-16,-40⟩ ⟨-40,64,16,-24⟩
        ⟨-40,64,16,-24⟩)
      (s6 ⟨-40,-64,16,24⟩ ⟨40,64,-16,-24⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨-128,0,0,0⟩ ⟨128,0,0,0⟩)
      (s6 ⟨-40,-64,16,24⟩ ⟨40,64,-16,-24⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨128,0,0,0⟩ ⟨-128,0,0,0⟩)
      (s6 ⟨-24,-64,-16,40⟩ ⟨24,64,16,-40⟩ ⟨128,0,0,0⟩ ⟨-128,0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩)
      (s6 ⟨-24,-64,-16,40⟩ ⟨24,64,16,-40⟩ ⟨-128,0,0,0⟩ ⟨128,0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩)
  | 2 => tab6
      (s6 ⟨104,-64,-16,8⟩ ⟨24,-64,16,40⟩ ⟨784,0,0,0⟩ ⟨128,-256,0,144⟩ ⟨112,192,32,-112⟩
        ⟨144,192,-32,-80⟩)
      (s6 ⟨-24,64,-16,-40⟩ ⟨-104,64,16,-8⟩ ⟨128,256,0,-144⟩ ⟨256,0,0,0⟩ ⟨-192,-320,0,160⟩
        ⟨-64,-64,0,32⟩)
      (s6 ⟨-64,0,0,0⟩ ⟨-128,0,0,-32⟩ ⟨104,64,-16,-8⟩ ⟨-24,-64,-16,40⟩ ⟨56,-128,16,80⟩
        ⟨56,128,16,-80⟩)
      (s6 ⟨-128,0,0,32⟩ ⟨320,0,0,0⟩ ⟨24,64,16,-40⟩ ⟨-104,-64,16,8⟩ ⟨-104,0,-48,0⟩ ⟨-8,0,16,0⟩)
      (s6 ⟨56,-128,16,80⟩ ⟨-8,0,16,0⟩ ⟨144,-192,-32,80⟩ ⟨-64,64,0,-32⟩ ⟨0,256,0,-128⟩ ⟨-128,0,0,0⟩)
      (s6 ⟨56,128,16,-80⟩ ⟨-104,0,-48,0⟩ ⟨112,-192,32,112⟩ ⟨-192,320,0,-160⟩ ⟨128,0,0,0⟩
        ⟨0,-256,0,128⟩)
  | _ => tab6
      (s6 ⟨88,64,16,-56⟩ ⟨-40,-64,16,24⟩ ⟨-64,0,0,0⟩ ⟨-128,0,0,32⟩ ⟨72,128,-16,-48⟩
        ⟨72,-128,-16,48⟩)
      (s6 ⟨40,64,-16,-24⟩ ⟨-88,-64,-16,56⟩ ⟨-128,0,0,-32⟩ ⟨320,0,0,0⟩ ⟨8,0,-16,0⟩ ⟨-152,0,48,0⟩)
      (s6 ⟨784,0,0,0⟩ ⟨128,-256,0,112⟩ ⟨88,-64,16,56⟩ ⟨40,-64,-16,24⟩ ⟨112,192,32,-112⟩
        ⟨144,192,-32,-80⟩)
      (s6 ⟨128,256,0,-112⟩ ⟨256,0,0,0⟩ ⟨-40,64,16,-24⟩ ⟨-88,64,-16,-56⟩ ⟨-64,-64,0,32⟩
        ⟨-192,-320,0,160⟩)
      (s6 ⟨144,-192,-32,80⟩ ⟨-192,320,0,-160⟩ ⟨72,128,-16,-48⟩ ⟨-152,0,48,0⟩ ⟨0,-256,0,128⟩
        ⟨128,0,0,0⟩)
      (s6 ⟨112,-192,32,112⟩ ⟨-64,64,0,-32⟩ ⟨72,-128,-16,48⟩ ⟨8,0,-16,0⟩ ⟨-128,0,0,0⟩ ⟨0,256,0,-128⟩)

/-- Full square obtained by extending the four representative rows. -/
@[expose] def sq : Raw := expand sqTab
/-- Full fourth power obtained by extending the four representative rows. -/
@[expose] def four : Raw := expand fourTab

private theorem sq_cells00 (j : Site) :
    dot (gen 1) (gen 1) (rep 0) (0,j) = sqTab 0 (0,j) := by
  fin_cases j <;> decide

private theorem sq_cells01 (j : Site) :
    dot (gen 1) (gen 1) (rep 0) (1,j) = sqTab 0 (1,j) := by
  fin_cases j <;> decide

private theorem sq_cells02 (j : Site) :
    dot (gen 1) (gen 1) (rep 0) (2,j) = sqTab 0 (2,j) := by
  fin_cases j <;> decide

private theorem sq_cells03 (j : Site) :
    dot (gen 1) (gen 1) (rep 0) (3,j) = sqTab 0 (3,j) := by
  fin_cases j <;> decide

private theorem sq_cells04 (j : Site) :
    dot (gen 1) (gen 1) (rep 0) (4,j) = sqTab 0 (4,j) := by
  fin_cases j <;> decide

private theorem sq_cells05 (j : Site) :
    dot (gen 1) (gen 1) (rep 0) (5,j) = sqTab 0 (5,j) := by
  fin_cases j <;> decide

private theorem sq_cells10 (j : Site) :
    dot (gen 1) (gen 1) (rep 1) (0,j) = sqTab 1 (0,j) := by
  fin_cases j <;> decide

private theorem sq_cells11 (j : Site) :
    dot (gen 1) (gen 1) (rep 1) (1,j) = sqTab 1 (1,j) := by
  fin_cases j <;> decide

private theorem sq_cells12 (j : Site) :
    dot (gen 1) (gen 1) (rep 1) (2,j) = sqTab 1 (2,j) := by
  fin_cases j <;> decide

private theorem sq_cells13 (j : Site) :
    dot (gen 1) (gen 1) (rep 1) (3,j) = sqTab 1 (3,j) := by
  fin_cases j <;> decide

private theorem sq_cells14 (j : Site) :
    dot (gen 1) (gen 1) (rep 1) (4,j) = sqTab 1 (4,j) := by
  fin_cases j <;> decide

private theorem sq_cells15 (j : Site) :
    dot (gen 1) (gen 1) (rep 1) (5,j) = sqTab 1 (5,j) := by
  fin_cases j <;> decide

private theorem sq_cells20 (j : Site) :
    dot (gen 1) (gen 1) (rep 2) (0,j) = sqTab 2 (0,j) := by
  fin_cases j <;> decide

private theorem sq_cells21 (j : Site) :
    dot (gen 1) (gen 1) (rep 2) (1,j) = sqTab 2 (1,j) := by
  fin_cases j <;> decide

private theorem sq_cells22 (j : Site) :
    dot (gen 1) (gen 1) (rep 2) (2,j) = sqTab 2 (2,j) := by
  fin_cases j <;> decide

private theorem sq_cells23 (j : Site) :
    dot (gen 1) (gen 1) (rep 2) (3,j) = sqTab 2 (3,j) := by
  fin_cases j <;> decide

private theorem sq_cells24 (j : Site) :
    dot (gen 1) (gen 1) (rep 2) (4,j) = sqTab 2 (4,j) := by
  fin_cases j <;> decide

private theorem sq_cells25 (j : Site) :
    dot (gen 1) (gen 1) (rep 2) (5,j) = sqTab 2 (5,j) := by
  fin_cases j <;> decide

private theorem sq_cells30 (j : Site) :
    dot (gen 1) (gen 1) (rep 3) (0,j) = sqTab 3 (0,j) := by
  fin_cases j <;> decide

private theorem sq_cells31 (j : Site) :
    dot (gen 1) (gen 1) (rep 3) (1,j) = sqTab 3 (1,j) := by
  fin_cases j <;> decide

private theorem sq_cells32 (j : Site) :
    dot (gen 1) (gen 1) (rep 3) (2,j) = sqTab 3 (2,j) := by
  fin_cases j <;> decide

private theorem sq_cells33 (j : Site) :
    dot (gen 1) (gen 1) (rep 3) (3,j) = sqTab 3 (3,j) := by
  fin_cases j <;> decide

private theorem sq_cells34 (j : Site) :
    dot (gen 1) (gen 1) (rep 3) (4,j) = sqTab 3 (4,j) := by
  fin_cases j <;> decide

private theorem sq_cells35 (j : Site) :
    dot (gen 1) (gen 1) (rep 3) (5,j) = sqTab 3 (5,j) := by
  fin_cases j <;> decide

theorem sq_cells : Cells (gen 1) (gen 1) sqTab := by
  rintro a ⟨i,j⟩
  fin_cases a <;> fin_cases i
  · exact sq_cells00 j
  · exact sq_cells01 j
  · exact sq_cells02 j
  · exact sq_cells03 j
  · exact sq_cells04 j
  · exact sq_cells05 j
  · exact sq_cells10 j
  · exact sq_cells11 j
  · exact sq_cells12 j
  · exact sq_cells13 j
  · exact sq_cells14 j
  · exact sq_cells15 j
  · exact sq_cells20 j
  · exact sq_cells21 j
  · exact sq_cells22 j
  · exact sq_cells23 j
  · exact sq_cells24 j
  · exact sq_cells25 j
  · exact sq_cells30 j
  · exact sq_cells31 j
  · exact sq_cells32 j
  · exact sq_cells33 j
  · exact sq_cells34 j
  · exact sq_cells35 j

private theorem four_cells00 (j : Site) :
    dot sq sq (rep 0) (0,j) = fourTab 0 (0,j) := by
  fin_cases j <;> decide

private theorem four_cells01 (j : Site) :
    dot sq sq (rep 0) (1,j) = fourTab 0 (1,j) := by
  fin_cases j <;> decide

private theorem four_cells02 (j : Site) :
    dot sq sq (rep 0) (2,j) = fourTab 0 (2,j) := by
  fin_cases j <;> decide

private theorem four_cells03 (j : Site) :
    dot sq sq (rep 0) (3,j) = fourTab 0 (3,j) := by
  fin_cases j <;> decide

private theorem four_cells04 (j : Site) :
    dot sq sq (rep 0) (4,j) = fourTab 0 (4,j) := by
  fin_cases j <;> decide

private theorem four_cells05 (j : Site) :
    dot sq sq (rep 0) (5,j) = fourTab 0 (5,j) := by
  fin_cases j <;> decide

private theorem four_cells10 (j : Site) :
    dot sq sq (rep 1) (0,j) = fourTab 1 (0,j) := by
  fin_cases j <;> decide

private theorem four_cells11 (j : Site) :
    dot sq sq (rep 1) (1,j) = fourTab 1 (1,j) := by
  fin_cases j <;> decide

private theorem four_cells12 (j : Site) :
    dot sq sq (rep 1) (2,j) = fourTab 1 (2,j) := by
  fin_cases j <;> decide

private theorem four_cells13 (j : Site) :
    dot sq sq (rep 1) (3,j) = fourTab 1 (3,j) := by
  fin_cases j <;> decide

private theorem four_cells14 (j : Site) :
    dot sq sq (rep 1) (4,j) = fourTab 1 (4,j) := by
  fin_cases j <;> decide

private theorem four_cells15 (j : Site) :
    dot sq sq (rep 1) (5,j) = fourTab 1 (5,j) := by
  fin_cases j <;> decide

private theorem four_cells20 (j : Site) :
    dot sq sq (rep 2) (0,j) = fourTab 2 (0,j) := by
  fin_cases j <;> decide

private theorem four_cells21 (j : Site) :
    dot sq sq (rep 2) (1,j) = fourTab 2 (1,j) := by
  fin_cases j <;> decide

private theorem four_cells22 (j : Site) :
    dot sq sq (rep 2) (2,j) = fourTab 2 (2,j) := by
  fin_cases j <;> decide

private theorem four_cells23 (j : Site) :
    dot sq sq (rep 2) (3,j) = fourTab 2 (3,j) := by
  fin_cases j <;> decide

private theorem four_cells24 (j : Site) :
    dot sq sq (rep 2) (4,j) = fourTab 2 (4,j) := by
  fin_cases j <;> decide

private theorem four_cells25 (j : Site) :
    dot sq sq (rep 2) (5,j) = fourTab 2 (5,j) := by
  fin_cases j <;> decide

private theorem four_cells30 (j : Site) :
    dot sq sq (rep 3) (0,j) = fourTab 3 (0,j) := by
  fin_cases j <;> decide

private theorem four_cells31 (j : Site) :
    dot sq sq (rep 3) (1,j) = fourTab 3 (1,j) := by
  fin_cases j <;> decide

private theorem four_cells32 (j : Site) :
    dot sq sq (rep 3) (2,j) = fourTab 3 (2,j) := by
  fin_cases j <;> decide

private theorem four_cells33 (j : Site) :
    dot sq sq (rep 3) (3,j) = fourTab 3 (3,j) := by
  fin_cases j <;> decide

private theorem four_cells34 (j : Site) :
    dot sq sq (rep 3) (4,j) = fourTab 3 (4,j) := by
  fin_cases j <;> decide

private theorem four_cells35 (j : Site) :
    dot sq sq (rep 3) (5,j) = fourTab 3 (5,j) := by
  fin_cases j <;> decide

theorem four_cells : Cells sq sq fourTab := by
  rintro a ⟨i,j⟩
  fin_cases a <;> fin_cases i
  · exact four_cells00 j
  · exact four_cells01 j
  · exact four_cells02 j
  · exact four_cells03 j
  · exact four_cells04 j
  · exact four_cells05 j
  · exact four_cells10 j
  · exact four_cells11 j
  · exact four_cells12 j
  · exact four_cells13 j
  · exact four_cells14 j
  · exact four_cells15 j
  · exact four_cells20 j
  · exact four_cells21 j
  · exact four_cells22 j
  · exact four_cells23 j
  · exact four_cells24 j
  · exact four_cells25 j
  · exact four_cells30 j
  · exact four_cells31 j
  · exact four_cells32 j
  · exact four_cells33 j
  · exact four_cells34 j
  · exact four_cells35 j

theorem tr_cell : trace four = Co.int 31296 := by decide

theorem sq_value (k : K) : view k sq = (view k (gen 1))^2 := by
  rw [pow_two]
  exact product k (stable_gen k 1) (stable_gen k 1) sq_cells

theorem sq_stable (k : K) : stable (view k sq) := by
  rw [sq_value, pow_two]
  exact stable_mul (stable_gen k 1) (stable_gen k 1)

theorem four_value (k : K) : view k four = (view k (gen 1))^4 := by
  calc
    _ = view k sq * view k sq := product k (sq_stable k) (sq_stable k) four_cells
    _ = ((view k (gen 1))^2)^2 := by rw [sq_value, ← pow_two]
    _ = _ := by rw [← pow_mul]

theorem four_stable (k : K) : stable (view k four) := by
  change stable (view k (expand fourTab))
  rw [product k (sq_stable k) (sq_stable k) four_cells]
  exact stable_mul (sq_stable k) (sq_stable k)

theorem short_trace : ((D 1)^4).trace = ((31296:ℤ) : ℂ) := by
  rw [← oriented 0 1 1 (by decide), ← four_value, ← read_trace, tr_cell, read_int]

end BHP9.Fresh.Scan
