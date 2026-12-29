module

public import Cyc22EraseWideMap
public import Cyc22EraseFirstChecks

public section

/- Single ordered mark; four exact spectral supports and one integral nonzero. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide.Guard09
open scoped BigOperators Classical

/-- Index of configuration 9 in the wide digit test. -/
abbrev ix : Index := 9

/- Each finite table is checked pointwise against its defining expression.
   The next stage uses the proved equality to avoid recomputing cofactors. -/
private def z₀Table (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 1 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 2 => ![0,-1,0,0,0,-1,0,0,2,-1,1] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![1,-1,1,-1,0,0,-1,0,1,0,0] t
  | 6 => ![1,0,0,1,0,-1,0,0,-1,1,-1] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 9 => ![0,1,-1,2,0,0,-1,0,0,0,-1] t
  | _ => ![0,0,0,0,0,0,0,0,0,0,0] t

private theorem z₀_eq : z₀ ix = z₀Table := by
  have h : ∀ k : Axis, ∀ t : Axis, z₀ ix k t = z₀Table k t := by
    decide +kernel
  exact funext fun k => funext (h k)

private def r₀Table (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 1 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 2 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 3 => ![2,-1,0,1,0,0,-1,-1,0,0,0] t
  | 4 => ![0,0,0,-1,0,-1,0,-1,1,2,0] t
  | 5 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 6 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 7 => ![0,0,2,1,-1,0,-1,0,-1,0,0] t
  | 8 => ![2,0,0,0,-1,-1,0,0,1,0,-1] t
  | 9 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | _ => ![0,0,0,0,0,0,0,0,0,0,0] t

private theorem r₀_eq : r₀ ix = r₀Table := by
  have h : ∀ k : Axis, ∀ t : Axis, r₀ ix k t = r₀Table k t := by
    decide +kernel
  exact funext fun k => funext (h k)

private def TTable (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![4,-1,2,1,-2,-2,-2,-2,1,2,-1] t
  | 1 => ![2,-2,-1,0,0,2,2,0,0,-1,-2] t
  | 2 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![-4,2,-1,1,2,-2,-2,2,1,-1,2] t
  | 5 => ![4,2,-2,-2,1,-1,-1,1,-2,-2,2] t
  | 6 => ![-2,-2,0,-1,5,-1,-1,5,-1,0,-2] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![0,2,3,-1,-2,-2,-2,-2,-1,3,2] t
  | 9 => ![-2,-1,-1,0,-2,5,5,-2,0,-1,-1] t
  | _ => ![-2,0,0,2,-2,1,1,-2,2,0,0] t

private theorem T_eq : T ix = TTable := by
  have h : ∀ k : Axis, ∀ t : Axis, T ix k t = TTable k t := by
    simp only [T,r₀_eq]
    decide +kernel
  exact funext fun k => funext (h k)

private def UTable (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![2,-1,0,2,0,-2,-2,0,2,0,-1] t
  | 1 => ![-4,3,1,-2,0,0,0,0,-2,1,3] t
  | 2 => ![-2,4,-3,1,1,-2,-2,1,1,-3,4] t
  | 3 => ![-2,0,0,2,-2,1,1,-2,2,0,0] t
  | 4 => ![2,-2,-1,0,0,2,2,0,0,-1,-2] t
  | 5 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 6 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 7 => ![4,0,2,-3,0,-1,-1,0,-3,2,0] t
  | 8 => ![0,-2,2,-2,3,-1,-1,3,-2,2,-2] t
  | 9 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | _ => ![0,-2,-1,2,-2,3,3,-2,2,-1,-2] t

private theorem U_eq : U ix = UTable := by
  have h : ∀ k : Axis, ∀ t : Axis, U ix k t = UTable k t := by
    simp only [U,z₀_eq]
    decide +kernel
  exact funext fun k => funext (h k)

private def aTable (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 1 => ![2,-2,16,-10,8,4,0,-4,-8,-12,6] t
  | 2 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![8,14,-24,4,-12,16,0,6,-10,-4,2] t
  | 6 => ![4,-4,10,2,16,-14,0,-8,6,-2,-10] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 9 => ![14,8,2,-4,12,6,0,-6,-12,-18,-2] t
  | _ => ![-6,6,-4,8,-2,10,-22,12,2,-8,4] t

private theorem a_eq : a ix = aTable := by
  have h : ∀ k : Axis, ∀ t : Axis, a ix k t = aTable k t := by
    simp only [a,T_eq]
    decide +kernel
  exact funext fun k => funext (h k)

private def bTable (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 1 => ![26,-14,-10,16,-2,2,6,-12,14,-4,-22] t
  | 2 => ![-24,-4,16,-8,12,10,8,6,-18,2,0] t
  | 3 => ![-8,6,-2,-10,26,-4,-12,24,-6,-14,0] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 6 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 7 => ![-10,2,-8,4,16,6,-4,8,-2,-12,0] t
  | 8 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 9 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | _ => ![-6,10,4,-24,14,-14,-20,18,-10,6,22] t

private theorem b_eq : b ix = bTable := by
  have h : ∀ k : Axis, ∀ t : Axis, b ix k t = bTable k t := by
    simp only [b,U_eq]
    decide +kernel
  exact funext fun k => funext (h k)

private def shortVectorTable (j : Axis) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 1 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 2 => ![-11,44,22,0,0,-11,0,11,-55,33,-33] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![-33,44,-22,33,11,-22,22,11,-44,11,-11] t
  | 6 => ![-33,-11,22,-22,-11,44,-11,11,33,-44,22] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 9 => ![-22,-33,44,-44,-11,0,22,22,22,-22,22] t
  | _ => ![0,0,0,0,0,0,0,0,0,0,0] t

private theorem shortVector_eq : shortVector ix = shortVectorTable := by
  have h : ∀ k : Axis, ∀ t : Axis, shortVector ix k t = shortVectorTable k t := by
    simp only [shortVector,z₀_eq]
    decide +kernel
  exact funext fun k => funext (h k)

private def leftTable (j : G) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![-4,-18,12,-24,6,-8,0,8,16,2,10] t
  | 1 => ![2,-2,16,-10,8,4,0,-4,-8,-12,6] t
  | 2 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![-10,10,-14,28,-18,2,0,-2,-4,16,-8] t
  | 5 => ![8,14,-24,4,-12,16,0,6,-10,-4,2] t
  | 6 => ![-2,2,6,10,-8,-4,22,-18,-14,12,-6] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![6,-6,-18,-8,2,-10,0,10,20,8,-4] t
  | 9 => ![14,8,2,-4,12,6,0,-6,-12,-18,-2] t
  | 10 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 11 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 12 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 13 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 14 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 15 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 16 => ![-6,-16,18,-14,-2,-12,22,-10,2,14,4] t
  | 17 => ![4,-4,10,2,16,-14,0,-8,6,-2,-10] t
  | 18 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 19 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 20 => ![-6,6,-4,8,-2,10,-22,12,2,-8,4] t
  | _ => ![-6,6,-4,8,-2,10,-22,12,2,-8,4] t

private theorem left_eq : left ix = leftTable := by
  have h : ∀ k : G, ∀ t : Axis, left ix k t = leftTable k t := by
    simp only [left,a_eq,T_eq]
    decide +kernel
  exact funext fun k => funext (h k)

private def rightTable (j : G) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![-22,0,0,-22,66,0,-22,44,-22,-22,0] t
  | 1 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 2 => ![11,44,-22,0,0,-33,22,-55,-11,55,-11] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![-33,44,-22,33,11,-22,22,11,-44,11,-11] t
  | 6 => ![33,-11,-22,22,-11,22,11,-33,11,22,-44] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 9 => ![-22,-33,44,-44,-11,0,22,22,22,-22,22] t
  | 10 => ![0,22,-66,0,22,-44,22,22,0,22,0] t
  | 11 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 12 => ![22,0,22,0,0,22,-66,0,22,-44,22] t
  | 13 => ![-11,44,22,0,0,-11,0,11,-55,33,-33] t
  | 14 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 15 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 16 => ![33,-44,0,33,-11,0,22,-33,22,-11,-11] t
  | 17 => ![-33,-11,22,-22,-11,44,-11,11,33,-44,22] t
  | 18 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 19 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 20 => ![22,-55,22,0,-55,22,-22,0,22,0,44] t
  | _ => ![0,0,0,0,0,0,0,0,0,0,0] t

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

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide.Guard09
end
