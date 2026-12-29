module

public import BHP9FreshPowers
public import BHP9FreshGenerated

public section

namespace BHP9.Fresh.Scan
open Orbit
open scoped Matrix

/-- Fourth power of the unnormalized generator minus its adjoint. -/
@[expose] def skew : Raw := minus four (starTable four)

/-- Four rows of the skew fourth-power difference left-multiplied by the fifth twist. -/
def leftBank : Bank :=
  fun a => match a.val with
  | 0 => tab6
      (s6 ⟨-384,0,0,0⟩ ⟨0,256,0,-128⟩ ⟨160,-64,-128,-160⟩ ⟨160,-64,-128,-160⟩ ⟨32,-64,128,224⟩
        ⟨32,-64,128,224⟩)
      (s6 ⟨0,-256,0,128⟩ ⟨384,0,0,0⟩ ⟨-160,64,128,160⟩ ⟨-160,64,128,160⟩ ⟨-32,64,-128,-224⟩
        ⟨-32,64,-128,-224⟩)
      (s6 ⟨32,64,128,-224⟩ ⟨-32,-64,-128,224⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,256,0,-128⟩ ⟨0,-256,0,128⟩)
      (s6 ⟨32,64,128,-224⟩ ⟨-32,-64,-128,224⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,-256,0,128⟩ ⟨0,256,0,-128⟩)
      (s6 ⟨160,64,-128,160⟩ ⟨-160,-64,128,-160⟩ ⟨0,-256,0,128⟩ ⟨0,256,0,-128⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩)
      (s6 ⟨160,64,-128,160⟩ ⟨-160,-64,128,-160⟩ ⟨0,256,0,-128⟩ ⟨0,-256,0,128⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩)
  | 1 => tab6
      (s6 ⟨0,256,0,-128⟩ ⟨-128,0,0,0⟩ ⟨96,-64,-128,-32⟩ ⟨96,-64,-128,-32⟩ ⟨-32,-64,128,96⟩
        ⟨-32,-64,128,96⟩)
      (s6 ⟨128,0,0,0⟩ ⟨0,-256,0,128⟩ ⟨-96,64,128,32⟩ ⟨-96,64,128,32⟩ ⟨32,64,-128,-96⟩
        ⟨32,64,-128,-96⟩)
      (s6 ⟨32,-64,-128,96⟩ ⟨-32,64,128,-96⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨-128,0,0,0⟩ ⟨128,0,0,0⟩)
      (s6 ⟨32,-64,-128,96⟩ ⟨-32,64,128,-96⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨128,0,0,0⟩ ⟨-128,0,0,0⟩)
      (s6 ⟨-96,-64,128,-32⟩ ⟨96,64,-128,32⟩ ⟨128,0,0,0⟩ ⟨-128,0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩)
      (s6 ⟨-96,-64,128,-32⟩ ⟨96,64,-128,32⟩ ⟨-128,0,0,0⟩ ⟨128,0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩)
  | 2 => tab6
      (s6 ⟨32,-64,128,224⟩ ⟨96,-64,-128,-32⟩ ⟨-256,0,256,0⟩ ⟨0,-128,-128,128⟩ ⟨-64,320,0,-224⟩
        ⟨192,-64,-128,-96⟩)
      (s6 ⟨-96,64,128,32⟩ ⟨-32,64,-128,-224⟩ ⟨0,128,-128,-128⟩ ⟨256,0,0,0⟩ ⟨-384,-64,384,32⟩
        ⟨256,-192,-256,288⟩)
      (s6 ⟨64,0,-256,0⟩ ⟨0,128,128,0⟩ ⟨32,64,128,-224⟩ ⟨-96,-64,128,-32⟩ ⟨320,-192,-320,256⟩
        ⟨-320,64,192,0⟩)
      (s6 ⟨0,-128,128,0⟩ ⟨-64,0,0,0⟩ ⟨96,64,-128,32⟩ ⟨-32,-64,-128,224⟩ ⟨128,64,64,64⟩
        ⟨-128,64,64,-320⟩)
      (s6 ⟨-320,-64,192,0⟩ ⟨-128,-64,64,320⟩ ⟨192,64,-128,96⟩ ⟨256,192,-256,-288⟩
        ⟨0,-128,0,-128⟩ ⟨0,0,128,0⟩)
      (s6 ⟨320,192,-320,-256⟩ ⟨128,-64,64,-64⟩ ⟨-64,-320,0,224⟩ ⟨-384,64,384,-32⟩ ⟨0,0,-128,0⟩
        ⟨0,128,0,128⟩)
  | _ => tab6
      (s6 ⟨160,64,-128,160⟩ ⟨32,-64,-128,96⟩ ⟨-192,0,256,0⟩ ⟨128,128,-128,-128⟩
        ⟨-128,64,-192,-64⟩ ⟨0,-192,320,-64⟩)
      (s6 ⟨-32,64,128,-96⟩ ⟨-160,-64,128,-160⟩ ⟨128,-128,-128,128⟩ ⟨-64,0,0,0⟩ ⟨-64,64,-64,256⟩
        ⟨192,64,-64,-128⟩)
      (s6 ⟨0,0,-256,0⟩ ⟨-128,-128,128,0⟩ ⟨160,-64,-128,-160⟩ ⟨-32,-64,128,96⟩ ⟨64,-64,128,160⟩
        ⟨-64,320,0,-96⟩)
      (s6 ⟨-128,128,128,0⟩ ⟨256,0,0,0⟩ ⟨32,64,-128,-96⟩ ⟨-160,64,128,160⟩ ⟨0,-192,256,-96⟩
        ⟨0,-64,-384,32⟩)
      (s6 ⟨-64,-320,0,96⟩ ⟨0,64,-384,-32⟩ ⟨0,192,320,64⟩ ⟨192,-64,-64,128⟩ ⟨0,128,0,-256⟩
        ⟨-128,0,128,0⟩)
      (s6 ⟨64,64,128,-160⟩ ⟨0,192,256,96⟩ ⟨-128,-64,-192,64⟩ ⟨-64,-64,-64,-256⟩ ⟨128,0,-128,0⟩
        ⟨0,-128,0,256⟩)

/-- Row representatives after completing conjugation by the exponent-five generator. -/
@[expose] def jointBank : Bank :=
  fun a => match a.val with
  | 0 => tab6
      (s6 ⟨0,0,0,0⟩ ⟨0,-2048,0,1024⟩ ⟨64,512,-128,320⟩ ⟨64,512,-128,320⟩ ⟨-64,512,128,-832⟩
        ⟨-64,512,128,-832⟩)
      (s6 ⟨0,2048,0,-1024⟩ ⟨0,0,0,0⟩ ⟨-64,-512,128,-320⟩ ⟨-64,-512,128,-320⟩ ⟨64,-512,-128,832⟩
        ⟨64,-512,-128,832⟩)
      (s6 ⟨-64,-512,128,832⟩ ⟨64,512,-128,-832⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,1792,0,-2816⟩
        ⟨0,-1792,0,2816⟩)
      (s6 ⟨-64,-512,128,832⟩ ⟨64,512,-128,-832⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨0,-1792,0,2816⟩
        ⟨0,1792,0,-2816⟩)
      (s6 ⟨64,-512,-128,-320⟩ ⟨-64,512,128,320⟩ ⟨0,-1792,0,-1024⟩ ⟨0,1792,0,1024⟩ ⟨0,0,0,0⟩
        ⟨0,0,0,0⟩)
      (s6 ⟨64,-512,-128,-320⟩ ⟨-64,512,128,320⟩ ⟨0,1792,0,1024⟩ ⟨0,-1792,0,-1024⟩ ⟨0,0,0,0⟩
        ⟨0,0,0,0⟩)
  | 1 => tab6
      (s6 ⟨0,2048,0,-1024⟩ ⟨0,0,0,0⟩ ⟨-320,-512,640,832⟩ ⟨-320,-512,640,832⟩
        ⟨320,-512,-640,-320⟩ ⟨320,-512,-640,-320⟩)
      (s6 ⟨0,0,0,0⟩ ⟨0,-2048,0,1024⟩ ⟨320,512,-640,-832⟩ ⟨320,512,-640,-832⟩ ⟨-320,512,640,320⟩
        ⟨-320,512,640,320⟩)
      (s6 ⟨-320,-512,640,-320⟩ ⟨320,512,-640,320⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨-512,0,256,0⟩ ⟨512,0,-256,0⟩)
      (s6 ⟨-320,-512,640,-320⟩ ⟨320,512,-640,320⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨512,0,-256,0⟩ ⟨-512,0,256,0⟩)
      (s6 ⟨320,-512,-640,832⟩ ⟨-320,512,640,-832⟩ ⟨256,0,256,0⟩ ⟨-256,0,-256,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩)
      (s6 ⟨320,-512,-640,832⟩ ⟨-320,512,640,-832⟩ ⟨-256,0,-256,0⟩ ⟨256,0,256,0⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩)
  | 2 => tab6
      (s6 ⟨64,-512,-128,832⟩ ⟨-320,512,640,320⟩ ⟨0,0,0,0⟩ ⟨256,0,-512,-1152⟩
        ⟨2176,-512,-1280,2176⟩ ⟨-2176,512,1280,-2176⟩)
      (s6 ⟨320,-512,-640,-320⟩ ⟨-64,512,128,-832⟩ ⟨256,0,-512,1152⟩ ⟨-512,0,1024,0⟩ ⟨0,0,0,0⟩
        ⟨0,0,0,0⟩)
      (s6 ⟨0,0,0,0⟩ ⟨0,-1536,0,768⟩ ⟨64,512,-128,-832⟩ ⟨320,512,-640,320⟩ ⟨-1344,256,384,-128⟩
        ⟨960,256,384,-128⟩)
      (s6 ⟨0,1536,0,-768⟩ ⟨0,0,0,0⟩ ⟨-320,-512,640,-320⟩ ⟨-64,-512,128,832⟩
        ⟨-576,2048,1152,-1024⟩ ⟨960,-2560,-1920,1280⟩)
      (s6 ⟨960,-256,384,128⟩ ⟨960,2560,-1920,-1280⟩ ⟨-2176,-512,1280,2176⟩ ⟨0,0,0,0⟩
        ⟨0,-1792,0,-1024⟩ ⟨256,0,256,0⟩)
      (s6 ⟨-1344,-256,384,128⟩ ⟨-576,-2048,1152,1024⟩ ⟨2176,512,-1280,-2176⟩ ⟨0,0,0,0⟩
        ⟨-256,0,-256,0⟩ ⟨0,1792,0,1024⟩)
  | _ => tab6
      (s6 ⟨-64,512,128,320⟩ ⟨-320,512,640,-832⟩ ⟨0,0,0,0⟩ ⟨0,-1536,0,768⟩ ⟨1344,256,-384,-128⟩
        ⟨-960,256,-384,-128⟩)
      (s6 ⟨320,-512,-640,832⟩ ⟨64,-512,-128,-320⟩ ⟨0,1536,0,-768⟩ ⟨0,0,0,0⟩
        ⟨-960,-2560,1920,1280⟩ ⟨576,2048,-1152,-1024⟩)
      (s6 ⟨0,0,0,0⟩ ⟨-256,0,512,1152⟩ ⟨-64,-512,128,-320⟩ ⟨320,512,-640,-832⟩
        ⟨-896,512,-1280,1664⟩ ⟨896,-512,1280,-1664⟩)
      (s6 ⟨-256,0,512,-1152⟩ ⟨512,0,-1024,0⟩ ⟨-320,-512,640,832⟩ ⟨64,512,-128,320⟩ ⟨0,0,0,0⟩
        ⟨0,0,0,0⟩)
      (s6 ⟨896,512,1280,1664⟩ ⟨0,0,0,0⟩ ⟨-960,-256,-384,128⟩ ⟨576,-2048,-1152,1024⟩
        ⟨0,1792,0,-2816⟩ ⟨-512,0,256,0⟩)
      (s6 ⟨-896,-512,-1280,-1664⟩ ⟨0,0,0,0⟩ ⟨1344,-256,-384,128⟩ ⟨-960,2560,1920,-1280⟩
        ⟨512,0,-256,0⟩ ⟨0,-1792,0,2816⟩)

/-- Full product of the exponent-five generator with the skew difference. -/
def first : Raw := expand leftBank
/-- Skew difference conjugated by the unnormalized exponent-five generator. -/
@[expose] def middle : Raw := expand jointBank

private theorem left_cells00 (j : Site) :
    dot (gen 5) skew (rep 0) (0,j) = leftBank 0 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells01 (j : Site) :
    dot (gen 5) skew (rep 0) (1,j) = leftBank 0 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells02 (j : Site) :
    dot (gen 5) skew (rep 0) (2,j) = leftBank 0 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells03 (j : Site) :
    dot (gen 5) skew (rep 0) (3,j) = leftBank 0 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells04 (j : Site) :
    dot (gen 5) skew (rep 0) (4,j) = leftBank 0 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells05 (j : Site) :
    dot (gen 5) skew (rep 0) (5,j) = leftBank 0 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells10 (j : Site) :
    dot (gen 5) skew (rep 1) (0,j) = leftBank 1 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells11 (j : Site) :
    dot (gen 5) skew (rep 1) (1,j) = leftBank 1 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells12 (j : Site) :
    dot (gen 5) skew (rep 1) (2,j) = leftBank 1 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells13 (j : Site) :
    dot (gen 5) skew (rep 1) (3,j) = leftBank 1 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells14 (j : Site) :
    dot (gen 5) skew (rep 1) (4,j) = leftBank 1 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells15 (j : Site) :
    dot (gen 5) skew (rep 1) (5,j) = leftBank 1 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells20 (j : Site) :
    dot (gen 5) skew (rep 2) (0,j) = leftBank 2 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells21 (j : Site) :
    dot (gen 5) skew (rep 2) (1,j) = leftBank 2 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells22 (j : Site) :
    dot (gen 5) skew (rep 2) (2,j) = leftBank 2 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells23 (j : Site) :
    dot (gen 5) skew (rep 2) (3,j) = leftBank 2 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells24 (j : Site) :
    dot (gen 5) skew (rep 2) (4,j) = leftBank 2 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells25 (j : Site) :
    dot (gen 5) skew (rep 2) (5,j) = leftBank 2 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells30 (j : Site) :
    dot (gen 5) skew (rep 3) (0,j) = leftBank 3 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells31 (j : Site) :
    dot (gen 5) skew (rep 3) (1,j) = leftBank 3 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells32 (j : Site) :
    dot (gen 5) skew (rep 3) (2,j) = leftBank 3 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells33 (j : Site) :
    dot (gen 5) skew (rep 3) (3,j) = leftBank 3 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells34 (j : Site) :
    dot (gen 5) skew (rep 3) (4,j) = leftBank 3 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem left_cells35 (j : Site) :
    dot (gen 5) skew (rep 3) (5,j) = leftBank 3 (5,j) := by
  fin_cases j <;> decide +kernel

theorem left_cells : Cells (gen 5) skew leftBank := by
  rintro a ⟨i,j⟩
  fin_cases a <;> fin_cases i
  · exact left_cells00 j
  · exact left_cells01 j
  · exact left_cells02 j
  · exact left_cells03 j
  · exact left_cells04 j
  · exact left_cells05 j
  · exact left_cells10 j
  · exact left_cells11 j
  · exact left_cells12 j
  · exact left_cells13 j
  · exact left_cells14 j
  · exact left_cells15 j
  · exact left_cells20 j
  · exact left_cells21 j
  · exact left_cells22 j
  · exact left_cells23 j
  · exact left_cells24 j
  · exact left_cells25 j
  · exact left_cells30 j
  · exact left_cells31 j
  · exact left_cells32 j
  · exact left_cells33 j
  · exact left_cells34 j
  · exact left_cells35 j

private theorem middle_cells00 (j : Site) :
    dot first (starTable (gen 5)) (rep 0) (0,j) = jointBank 0 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells01 (j : Site) :
    dot first (starTable (gen 5)) (rep 0) (1,j) = jointBank 0 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells02 (j : Site) :
    dot first (starTable (gen 5)) (rep 0) (2,j) = jointBank 0 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells03 (j : Site) :
    dot first (starTable (gen 5)) (rep 0) (3,j) = jointBank 0 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells04 (j : Site) :
    dot first (starTable (gen 5)) (rep 0) (4,j) = jointBank 0 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells05 (j : Site) :
    dot first (starTable (gen 5)) (rep 0) (5,j) = jointBank 0 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells10 (j : Site) :
    dot first (starTable (gen 5)) (rep 1) (0,j) = jointBank 1 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells11 (j : Site) :
    dot first (starTable (gen 5)) (rep 1) (1,j) = jointBank 1 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells12 (j : Site) :
    dot first (starTable (gen 5)) (rep 1) (2,j) = jointBank 1 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells13 (j : Site) :
    dot first (starTable (gen 5)) (rep 1) (3,j) = jointBank 1 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells14 (j : Site) :
    dot first (starTable (gen 5)) (rep 1) (4,j) = jointBank 1 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells15 (j : Site) :
    dot first (starTable (gen 5)) (rep 1) (5,j) = jointBank 1 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells20 (j : Site) :
    dot first (starTable (gen 5)) (rep 2) (0,j) = jointBank 2 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells21 (j : Site) :
    dot first (starTable (gen 5)) (rep 2) (1,j) = jointBank 2 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells22 (j : Site) :
    dot first (starTable (gen 5)) (rep 2) (2,j) = jointBank 2 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells23 (j : Site) :
    dot first (starTable (gen 5)) (rep 2) (3,j) = jointBank 2 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells24 (j : Site) :
    dot first (starTable (gen 5)) (rep 2) (4,j) = jointBank 2 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells25 (j : Site) :
    dot first (starTable (gen 5)) (rep 2) (5,j) = jointBank 2 (5,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells30 (j : Site) :
    dot first (starTable (gen 5)) (rep 3) (0,j) = jointBank 3 (0,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells31 (j : Site) :
    dot first (starTable (gen 5)) (rep 3) (1,j) = jointBank 3 (1,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells32 (j : Site) :
    dot first (starTable (gen 5)) (rep 3) (2,j) = jointBank 3 (2,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells33 (j : Site) :
    dot first (starTable (gen 5)) (rep 3) (3,j) = jointBank 3 (3,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells34 (j : Site) :
    dot first (starTable (gen 5)) (rep 3) (4,j) = jointBank 3 (4,j) := by
  fin_cases j <;> decide +kernel

private theorem middle_cells35 (j : Site) :
    dot first (starTable (gen 5)) (rep 3) (5,j) = jointBank 3 (5,j) := by
  fin_cases j <;> decide +kernel

theorem middle_cells : Cells first (starTable (gen 5)) jointBank := by
  rintro a ⟨i,j⟩
  fin_cases a <;> fin_cases i
  · exact middle_cells00 j
  · exact middle_cells01 j
  · exact middle_cells02 j
  · exact middle_cells03 j
  · exact middle_cells04 j
  · exact middle_cells05 j
  · exact middle_cells10 j
  · exact middle_cells11 j
  · exact middle_cells12 j
  · exact middle_cells13 j
  · exact middle_cells14 j
  · exact middle_cells15 j
  · exact middle_cells20 j
  · exact middle_cells21 j
  · exact middle_cells22 j
  · exact middle_cells23 j
  · exact middle_cells24 j
  · exact middle_cells25 j
  · exact middle_cells30 j
  · exact middle_cells31 j
  · exact middle_cells32 j
  · exact middle_cells33 j
  · exact middle_cells34 j
  · exact middle_cells35 j

theorem skew_stable (k : K) : stable (view k skew) := by
  rw [skew, view_minus, view_star]
  exact stable_sub (four_stable k) (stable_adj (four_stable k))

theorem skew_value (k : K) : view k skew = active (view k (gen 1)) := by
  rw [skew, view_minus, view_star, four_value]; rfl

theorem first_value (k : K) : view k first = view k (gen 5) * view k skew :=
  product k (stable_gen k 5) (skew_stable k) left_cells

theorem middle_value (k : K) :
    view k middle = push (view k (gen 5)) (active (view k (gen 1))) := by
  have h : stable (view k first) := by
    rw [first_value]
    exact stable_mul (stable_gen k 5) (skew_stable k)
  have g : stable (view k (starTable (gen 5))) := by
    rw [view_star]
    exact stable_adj (stable_gen k 5)
  change view k (expand jointBank) = _
  rw [product k h g middle_cells, view_star, first_value, skew_value]; rfl

end BHP9.Fresh.Scan
