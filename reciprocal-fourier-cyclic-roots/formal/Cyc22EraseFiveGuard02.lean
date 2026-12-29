module

public import Cyc22EraseFiveMap
public import Cyc22EraseFirstChecks

public section

/- Single ordered mark; four exact spectral supports and one integral nonzero. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five.Guard02
open scoped BigOperators Classical

/-- Index of configuration 2 in the five-case digit test. -/
abbrev ix : Index := 2

/- Each finite table is checked pointwise against its defining expression.
   The next stage uses the proved equality to avoid recomputing cofactors. -/
private def z₀Table (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![-4,1,-2,-1,2,2,2,2,-1,-2,1] t
  | 1 => ![2,0,2,-1,-2,0,0,-2,-1,2,0] t
  | 2 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![0,-1,-2,0,-1,2,-4,3,3,0,0] t
  | 6 => ![0,0,0,3,3,-4,2,-1,0,-2,-1] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 9 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | _ => ![2,0,2,-1,-2,0,0,-2,-1,2,0] t

private theorem z₀_eq : z₀ ix = z₀Table := by
  have h : ∀ k : Axis, ∀ t : Axis, z₀ ix k t = z₀Table k t := by
    decide +kernel
  exact funext fun k => funext (h k)

private def r₀Table (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![0,-1,-2,3,2,-2,-2,2,3,-2,-1] t
  | 1 => ![4,0,-3,0,-1,2,2,-1,0,-3,0] t
  | 2 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 6 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 7 => ![2,2,-4,-1,3,-1,-1,3,-1,-4,2] t
  | 8 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 9 => ![-2,0,0,2,-2,1,1,-2,2,0,0] t
  | _ => ![-2,1,0,-2,0,2,2,0,-2,0,1] t

private theorem r₀_eq : r₀ ix = r₀Table := by
  have h : ∀ k : Axis, ∀ t : Axis, r₀ ix k t = r₀Table k t := by
    decide +kernel
  exact funext fun k => funext (h k)

private def TTable (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![2,2,-9,2,2,2,2,2,2,-9,2] t
  | 1 => ![4,-7,-7,4,4,4,-7,4,4,-7,4] t
  | 2 => ![-6,5,-6,5,5,-6,-6,5,5,5,-6] t
  | 3 => ![1,1,1,1,1,1,-10,1,12,1,-10] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 6 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![1,-10,1,12,1,-10,1,1,1,1,1] t
  | 9 => ![-6,-6,5,5,5,-6,-6,5,5,-6,5] t
  | _ => ![4,4,-7,4,4,-7,4,4,4,-7,-7] t

private theorem T_eq : T ix = TTable := by
  have h : ∀ k : Axis, ∀ t : Axis, T ix k t = TTable k t := by
    simp only [T,r₀_eq]
    decide +kernel
  exact funext fun k => funext (h k)

private def aTable (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![-121,22,44,-55,-33,110,11,-88,55,77,-22] t
  | 1 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 2 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 3 => ![33,-66,-44,99,0,-99,44,66,-33,-11,11] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 6 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 9 => ![-110,0,110,-22,-33,77,-55,-66,44,33,22] t
  | _ => ![-44,44,11,-22,-55,33,121,-33,-66,22,-11] t

private theorem a_eq : a ix = aTable := by
  have h : ∀ k : Axis, ∀ t : Axis, a ix k t = aTable k t := by
    simp only [a]
    decide +kernel
  exact funext fun k => funext (h k)

private def bTable (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 1 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 2 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![88,22,-44,11,-55,0,-66,-11,44,-22,33] t
  | 5 => ![33,-11,66,22,-22,55,11,-33,-77,0,-44] t
  | 6 => ![33,-44,0,-77,-33,11,55,-22,22,66,-11] t
  | 7 => ![88,33,-22,44,-11,-66,0,-55,11,-44,22] t
  | 8 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 9 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | _ => ![0,0,0,0,0,0,0,0,0,0,0] t

private theorem b_eq : b ix = bTable := by
  have h : ∀ k : Axis, ∀ t : Axis, b ix k t = bTable k t := by
    simp only [b]
    decide +kernel
  exact funext fun k => funext (h k)

private def shortVectorTable (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![242,0,0,0,-121,0,0,-121,0,0,0] t
  | 1 => ![0,0,-121,0,121,0,0,121,0,-121,0] t
  | 2 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![-121,0,121,121,0,-121,121,-121,-121,121,0] t
  | 6 => ![-121,0,121,-121,-121,121,-121,0,121,121,0] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 9 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | _ => ![0,0,-121,0,121,0,0,121,0,-121,0] t

private theorem shortVector_eq : shortVector ix = shortVectorTable := by
  have h : ∀ k : Axis, ∀ t : Axis, shortVector ix k t = shortVectorTable k t := by
    simp only [shortVector,z₀_eq]
    decide +kernel
  exact funext fun k => funext (h k)

private def leftTable (j : G) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![33,0,-44,55,-11,-44,55,44,-55,-77,44] t
  | 1 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 2 => ![-88,0,0,44,-44,-22,44,22,-44,66,22] t
  | 3 => ![33,-66,-44,99,0,-99,44,66,-33,-11,11] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 6 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![-22,44,22,-44,22,44,-22,-88,66,66,-88] t
  | 9 => ![-110,0,110,-22,-33,77,-55,-66,44,33,22] t
  | 10 => ![-44,-22,33,22,11,-11,-11,-33,44,22,-11] t
  | 11 => ![-121,22,44,-55,-33,110,11,-88,55,77,-22] t
  | 12 => ![-88,-22,44,-22,-66,110,22,-44,0,44,22] t
  | 13 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 14 => ![-55,-22,110,-33,-88,77,0,-44,-11,33,33] t
  | 15 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 16 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 17 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 18 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 19 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 20 => ![22,22,-44,-22,55,-33,33,22,0,-33,-22] t
  | _ => ![-44,44,11,-22,-55,33,121,-33,-66,22,-11] t

private theorem left_eq : left ix = leftTable := by
  have h : ∀ k : G, ∀ t : Axis, left ix k t = leftTable k t := by
    simp only [left,a_eq,T_eq]
    decide +kernel
  exact funext fun k => funext (h k)

private def rightTable (j : G) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 1 => ![0,0,-121,0,121,0,0,121,0,-121,0] t
  | 2 => ![0,0,-121,121,0,0,0,0,121,-121,0] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![0,-242,0,0,121,121,121,121,0,0,-242] t
  | 5 => ![-121,0,121,121,0,-121,121,-121,-121,121,0] t
  | 6 => ![-121,0,-121,242,0,0,242,-121,0,-121,0] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![0,0,121,-121,0,0,0,0,-121,121,0] t
  | 9 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 10 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 11 => ![242,0,0,0,-121,0,0,-121,0,0,0] t
  | 12 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 13 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 14 => ![0,121,121,-121,0,-121,-121,0,-121,121,121] t
  | 15 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 16 => ![121,121,0,-121,-121,0,-242,0,121,0,121] t
  | 17 => ![-121,0,121,-121,-121,121,-121,0,121,121,0] t
  | 18 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 19 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 20 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | _ => ![0,0,-121,0,121,0,0,121,0,-121,0] t

private theorem right_eq : right ix = rightTable := by
  have h : ∀ k : G, ∀ t : Axis, right ix k t = rightTable k t := by
    simp only [right,b_eq,shortVector_eq]
    decide +kernel
  exact funext fun k => funext (h k)

theorem at0 : At ix 0 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at1 : At ix 1 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at2 : At ix 2 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at3 : At ix 3 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at4 : At ix 4 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at5 : At ix 5 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at6 : At ix 6 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at7 : At ix 7 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at8 : At ix 8 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at9 : At ix 9 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at10 : At ix 10 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at11 : At ix 11 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at12 : At ix 12 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at13 : At ix 13 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at14 : At ix 14 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at15 : At ix 15 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at16 : At ix 16 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at17 : At ix 17 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at18 : At ix 18 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at19 : At ix 19 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at20 : At ix 20 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem at21 : At ix 21 := by
  simp only [At,left_eq,right_eq]
  decide +kernel

theorem all_rows (i : G) : At ix i := by
  rcases First.labels i with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact at0
  · exact at1
  · exact at2
  · exact at3
  · exact at4
  · exact at5
  · exact at6
  · exact at7
  · exact at8
  · exact at9
  · exact at10
  · exact at11
  · exact at12
  · exact at13
  · exact at14
  · exact at15
  · exact at16
  · exact at17
  · exact at18
  · exact at19
  · exact at20
  · exact at21

theorem paid : Paid ix := by
  simp only [Paid,code,left_eq,right_eq]
  decide +kernel

theorem result (q : ℂ) (hq : IsPrimitiveRoot q 22) : Radial q (A ix) (V ix) :=
  certify ix all_rows paid q hq

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five.Guard02
end
