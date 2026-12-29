module

public import BHP9FreshTail

public section

namespace BHP9.Fresh.Scan

/-- Zero, one or two successive conjugations of the skew fourth-power difference. -/
inductive Branch where
  | plain
  | once
  | twice (a : Fin 3)

/-- Read the exact probe entry from the specified conjugation branch. -/
def pick (b : Branch) (i : Grid.N) : Co :=
  match b with
  | .plain => skew (Grid.probe i).1 (Grid.probe i).2
  | .once => middle (Grid.probe i).1 (Grid.probe i).2
  | .twice a => tail a i

/-- Complex matrix obtained by evaluating the branch at a selected primitive twelfth root. -/
@[expose] noncomputable def visible (k : K) (b : Branch) : Mat :=
  let X := active (view k (gen 1))
  let Y := push (view k (gen 5)) X
  match b with
  | .plain => X
  | .once => Y
  | .twice a => push (view k (gen (lane a))) Y

theorem pick_read (k : K) (b : Branch) (i : Grid.N) :
    read k (pick b i) = visible k b (Grid.probe i).1 (Grid.probe i).2 := by
  cases b with
  | plain =>
    change view k skew (Grid.probe i).1 (Grid.probe i).2 = _
    rw [skew_value]; rfl
  | once =>
    change view k middle (Grid.probe i).1 (Grid.probe i).2 = _
    rw [middle_value]; rfl
  | twice a =>
    change read k (tail a i) = _
    rw [tail_value, middle_value]; rfl

/-- Fifteen entries of the fourth power minus its adjoint before conjugation. -/
private def row0 : Grid.N → Co :=
  Grid.choose15 (α := Co)
    ⟨16,0,-32,-48⟩ ⟨-16,0,32,-48⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨-16,0,32,16⟩
    ⟨0,0,0,0⟩ ⟨0,0,0,0⟩ ⟨-16,0,32,-16⟩ ⟨0,0,0,0⟩ ⟨0,0,0,0⟩
    ⟨-32,0,64,-32⟩ ⟨0,0,0,-64⟩ ⟨-32,0,64,-32⟩ ⟨-16,0,32,32⟩ ⟨-16,0,32,32⟩

/-- Fifteen entries after conjugating the skew difference by the exponent-five generator. -/
private def row1 : Grid.N → Co :=
  Grid.choose15 (α := Co)
    ⟨64,512,-128,320⟩ ⟨-64,-512,128,832⟩ ⟨0,-2048,0,1024⟩ ⟨0,1792,0,-2816⟩ ⟨-320,-512,640,832⟩
    ⟨-512,0,256,0⟩ ⟨0,1792,0,-2816⟩ ⟨-320,-512,640,-320⟩ ⟨-512,0,256,0⟩ ⟨0,0,0,0⟩
    ⟨2176,-512,-1280,2176⟩ ⟨0,-1536,0,768⟩ ⟨2176,-512,-1280,2176⟩ ⟨-1344,256,384,-128⟩
      ⟨-1344,256,384,-128⟩

/-- Fifteen entries after successive conjugations by exponents five and one. -/
private def row2 : Grid.N → Co :=
  Grid.choose15 (α := Co)
    ⟨2304,18432,-4608,11520⟩ ⟨-2304,-18432,4608,29952⟩ ⟨0,-73728,0,36864⟩ ⟨0,-101376,0,36864⟩
      ⟨13056,-18432,-26112,29952⟩
    ⟨-3072,0,-3072,0⟩ ⟨0,-101376,0,36864⟩ ⟨13056,-18432,-26112,-11520⟩ ⟨-3072,0,-3072,0⟩
      ⟨-12288,0,24576,0⟩
    ⟨29184,-61440,-76800,-19968⟩ ⟨0,-43008,0,21504⟩ ⟨29184,-61440,-76800,-19968⟩
      ⟨19200,3072,-10752,62976⟩ ⟨19200,3072,-10752,62976⟩

/-- Fifteen entries after two conjugations by the generator of exponent five. -/
private def row3 : Grid.N → Co :=
  Grid.choose15 (α := Co)
    ⟨2304,-18432,-4608,11520⟩ ⟨-2304,18432,4608,-6912⟩ ⟨0,73728,0,-36864⟩ ⟨0,-36864,0,27648⟩
      ⟨3840,18432,-7680,-34560⟩
    ⟨-113664,0,116736,0⟩ ⟨0,-36864,0,27648⟩ ⟨3840,18432,-7680,16128⟩ ⟨-113664,0,116736,0⟩
      ⟨43008,0,-86016,0⟩
    ⟨-16896,-24576,70656,-10752⟩ ⟨0,12288,0,21504⟩ ⟨-16896,-24576,70656,-10752⟩
      ⟨37632,12288,-1536,7680⟩ ⟨37632,12288,-1536,7680⟩

/-- Fifteen entries after successive conjugations by exponents five and eleven. -/
private def row4 : Grid.N → Co :=
  Grid.choose15 (α := Co)
    ⟨-9984,6144,19968,17664⟩ ⟨9984,-6144,-19968,23808⟩ ⟨0,-24576,0,12288⟩ ⟨0,3072,0,30720⟩
      ⟨31488,-6144,-62976,-31488⟩
    ⟨33792,0,-58368,0⟩ ⟨0,3072,0,30720⟩ ⟨31488,-6144,-62976,37632⟩ ⟨33792,0,-58368,0⟩
      ⟨-36864,0,73728,0⟩
    ⟨66048,-24576,-3072,-19968⟩ ⟨0,-55296,0,82944⟩ ⟨66048,-24576,-3072,-19968⟩
      ⟨-48384,21504,-41472,-10752⟩ ⟨-48384,21504,-41472,-10752⟩

/-- Tabulated twelfth-root coefficients of a branch at one probe. -/
def catalog (b : Branch) : Grid.N → Co :=
  match b with
  | .plain => row0
  | .once => row1
  | .twice a =>
    match a.val with
    | 0 => row2
    | 1 => row3
    | _ => row4

private theorem pick0 (i : Grid.N) : catalog .plain i = pick .plain i := by
  fin_cases i <;> decide +kernel

private theorem pick1 (i : Grid.N) : catalog .once i = pick .once i := by
  fin_cases i <;> decide +kernel

private theorem pick2 (i : Grid.N) : catalog (.twice 0) i = pick (.twice 0) i := by
  fin_cases i <;> decide +kernel

private theorem pick3 (i : Grid.N) : catalog (.twice 1) i = pick (.twice 1) i := by
  fin_cases i <;> decide +kernel

private theorem pick4 (i : Grid.N) : catalog (.twice 2) i = pick (.twice 2) i := by
  fin_cases i <;> decide +kernel

theorem catalog_eq (b : Branch) (i : Grid.N) : catalog b i = pick b i := by
  cases b with
  | plain => exact pick0 i
  | once => exact pick1 i
  | twice a =>
    fin_cases a
    · exact pick2 i
    · exact pick3 i
    · exact pick4 i

/-- Branch producing each tangent column up to a root substitution and a sign. -/
@[expose] def column : Grid.N → Branch :=
  Grid.choose15 (α := Branch)
    .plain .plain .once .once .once .once
    (.twice 0) (.twice 1) (.twice 2) (.twice 2) (.twice 1)
    (.twice 0) (.twice 1) (.twice 0) (.twice 2)

/-- Primitive-root substitution for each tangent column. -/
@[expose] def place : Grid.N → K :=
  Grid.choose15 0 1 0 3 1 2 0 0 0 3 3 3 1 1 1

/-- Sign correcting the orientation of the skew difference for each column. -/
@[expose] def sign : Grid.N → ℤ :=
  Grid.choose15 (α := ℤ) 1 1 1 (-1) 1 (-1) 1 1 1 (-1) (-1) (-1) 1 1 1

/-- Apply the selected sign and root substitution to a branch entry. -/
def assembled (i j : Grid.N) : Co :=
  Co.times (sign j) (substAt (place j) (catalog (column j) i))

private theorem col0 (i : Grid.N) : Grid.packet i 0 = assembled i 0 := by
  fin_cases i <;> decide +kernel

private theorem col1 (i : Grid.N) : Grid.packet i 1 = assembled i 1 := by
  fin_cases i <;> decide +kernel

private theorem col2 (i : Grid.N) : Grid.packet i 2 = assembled i 2 := by
  fin_cases i <;> decide +kernel

private theorem col3 (i : Grid.N) : Grid.packet i 3 = assembled i 3 := by
  fin_cases i <;> decide +kernel

private theorem col4 (i : Grid.N) : Grid.packet i 4 = assembled i 4 := by
  fin_cases i <;> decide +kernel

private theorem col5 (i : Grid.N) : Grid.packet i 5 = assembled i 5 := by
  fin_cases i <;> decide +kernel

private theorem col6 (i : Grid.N) : Grid.packet i 6 = assembled i 6 := by
  fin_cases i <;> decide +kernel

private theorem col7 (i : Grid.N) : Grid.packet i 7 = assembled i 7 := by
  fin_cases i <;> decide +kernel

private theorem col8 (i : Grid.N) : Grid.packet i 8 = assembled i 8 := by
  fin_cases i <;> decide +kernel

private theorem col9 (i : Grid.N) : Grid.packet i 9 = assembled i 9 := by
  fin_cases i <;> decide +kernel

private theorem col10 (i : Grid.N) : Grid.packet i 10 = assembled i 10 := by
  fin_cases i <;> decide +kernel

private theorem col11 (i : Grid.N) : Grid.packet i 11 = assembled i 11 := by
  fin_cases i <;> decide +kernel

private theorem col12 (i : Grid.N) : Grid.packet i 12 = assembled i 12 := by
  fin_cases i <;> decide +kernel

private theorem col13 (i : Grid.N) : Grid.packet i 13 = assembled i 13 := by
  fin_cases i <;> decide +kernel

private theorem col14 (i : Grid.N) : Grid.packet i 14 = assembled i 14 := by
  fin_cases i <;> decide +kernel

theorem all_slots (i j : Grid.N) : Grid.packet i j = assembled i j := by
  fin_cases j
  · exact col0 i
  · exact col1 i
  · exact col2 i
  · exact col3 i
  · exact col4 i
  · exact col5 i
  · exact col6 i
  · exact col7 i
  · exact col8 i
  · exact col9 i
  · exact col10 i
  · exact col11 i
  · exact col12 i
  · exact col13 i
  · exact col14 i

theorem physical_slots (i j : Grid.N) :
    Co.ev (Grid.packet i j) =
      (sign j : ℂ) * visible (place j) (column j) (Grid.probe i).1 (Grid.probe i).2 := by
  rw [all_slots, assembled, Co.ev_times, ev_subst, catalog_eq, pick_read]

end BHP9.Fresh.Scan
