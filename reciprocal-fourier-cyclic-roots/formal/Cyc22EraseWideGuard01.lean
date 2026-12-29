module

public import Cyc22EraseWideMap
public import Cyc22EraseFirstChecks

public section

/- Single ordered mark; four exact spectral supports and one integral nonzero. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide.Guard01
open scoped BigOperators Classical

/-- Index of configuration 1 in the wide digit test. -/
abbrev ix : Index := 1

/- Check each packet once before reusing the entries in the Fourier sums. -/
private def leftTable (j : G) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![4,-12,16,0,-16,12,-4,2,-14,14,-2] t
  | 1 => ![8,-2,-12,0,12,2,-8,4,-6,6,-4] t
  | 2 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 3 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 4 => ![18,-10,6,0,-6,10,-18,20,-8,8,-20] t
  | 5 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 6 => ![8,-2,10,0,-10,2,-8,4,16,-16,-4] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![4,-12,16,0,-16,12,-4,2,-14,14,-2] t
  | 9 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 10 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 11 => ![-10,8,-18,0,18,-8,10,-16,2,-2,16] t
  | 12 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 13 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 14 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 15 => ![-2,6,-8,0,8,-6,2,-12,18,-18,12] t
  | 16 => ![-10,8,4,0,-4,-8,10,6,2,-2,-6] t
  | 17 => ![-12,14,-4,0,4,-14,12,-6,-2,2,6] t
  | 18 => ![-2,6,-8,0,8,-6,2,10,-4,4,-10] t
  | 19 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 20 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | _ => ![-6,-4,-2,0,2,4,6,-14,10,-10,14] t

private theorem leftAt0 : ∀ t : Axis, left ix 0 t = leftTable 0 t :=
  by decide +kernel

private theorem leftAt1 : ∀ t : Axis, left ix 1 t = leftTable 1 t :=
  by decide +kernel

private theorem leftAt2 : ∀ t : Axis, left ix 2 t = leftTable 2 t :=
  by decide +kernel

private theorem leftAt3 : ∀ t : Axis, left ix 3 t = leftTable 3 t :=
  by decide +kernel

private theorem leftAt4 : ∀ t : Axis, left ix 4 t = leftTable 4 t :=
  by decide +kernel

private theorem leftAt5 : ∀ t : Axis, left ix 5 t = leftTable 5 t :=
  by decide +kernel

private theorem leftAt6 : ∀ t : Axis, left ix 6 t = leftTable 6 t :=
  by decide +kernel

private theorem leftAt7 : ∀ t : Axis, left ix 7 t = leftTable 7 t :=
  by decide +kernel

private theorem leftAt8 : ∀ t : Axis, left ix 8 t = leftTable 8 t :=
  by decide +kernel

private theorem leftAt9 : ∀ t : Axis, left ix 9 t = leftTable 9 t :=
  by decide +kernel

private theorem leftAt10 : ∀ t : Axis, left ix 10 t = leftTable 10 t :=
  by decide +kernel

private theorem leftAt11 : ∀ t : Axis, left ix 11 t = leftTable 11 t :=
  by decide +kernel

private theorem leftAt12 : ∀ t : Axis, left ix 12 t = leftTable 12 t :=
  by decide +kernel

private theorem leftAt13 : ∀ t : Axis, left ix 13 t = leftTable 13 t :=
  by decide +kernel

private theorem leftAt14 : ∀ t : Axis, left ix 14 t = leftTable 14 t :=
  by decide +kernel

private theorem leftAt15 : ∀ t : Axis, left ix 15 t = leftTable 15 t :=
  by decide +kernel

private theorem leftAt16 : ∀ t : Axis, left ix 16 t = leftTable 16 t :=
  by decide +kernel

private theorem leftAt17 : ∀ t : Axis, left ix 17 t = leftTable 17 t :=
  by decide +kernel

private theorem leftAt18 : ∀ t : Axis, left ix 18 t = leftTable 18 t :=
  by decide +kernel

private theorem leftAt19 : ∀ t : Axis, left ix 19 t = leftTable 19 t :=
  by decide +kernel

private theorem leftAt20 : ∀ t : Axis, left ix 20 t = leftTable 20 t :=
  by decide +kernel

private theorem leftAt21 : ∀ t : Axis, left ix 21 t = leftTable 21 t :=
  by decide +kernel

private theorem left_eq : left ix = leftTable := by
  funext j t
  rcases First.labels j with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact leftAt0 t
  · exact leftAt1 t
  · exact leftAt2 t
  · exact leftAt3 t
  · exact leftAt4 t
  · exact leftAt5 t
  · exact leftAt6 t
  · exact leftAt7 t
  · exact leftAt8 t
  · exact leftAt9 t
  · exact leftAt10 t
  · exact leftAt11 t
  · exact leftAt12 t
  · exact leftAt13 t
  · exact leftAt14 t
  · exact leftAt15 t
  · exact leftAt16 t
  · exact leftAt17 t
  · exact leftAt18 t
  · exact leftAt19 t
  · exact leftAt20 t
  · exact leftAt21 t

private def rightTable (j : G) (t : Axis) : ℤ :=
  match j.val with
  | 0 => ![-22,0,0,22,-22,0,-22,0,22,0,22] t
  | 1 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 2 => ![-22,-22,22,22,-22,-22,44,0,22,-11,-11] t
  | 3 => ![0,-22,0,-22,33,11,-33,44,-11,0,0] t
  | 4 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 5 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 6 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 7 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 8 => ![-22,22,0,-22,0,0,-11,44,-11,-11,11] t
  | 9 => ![0,0,-22,22,-11,-11,22,-22,0,0,22] t
  | 10 => ![44,22,0,-22,22,-22,0,0,0,-22,-22] t
  | 11 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 12 => ![22,0,-22,-44,22,22,0,0,0,22,-22] t
  | 13 => ![-22,22,0,0,-22,0,0,22,-22,11,11] t
  | 14 => ![22,0,-22,22,-11,11,11,-44,11,0,0] t
  | 15 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 16 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 17 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 18 => ![0,0,0,0,0,0,0,0,0,0,0] t
  | 19 => ![22,0,22,0,0,0,11,-44,33,-11,-33] t
  | 20 => ![-22,-22,22,22,11,11,-22,0,-44,22,22] t
  | _ => ![0,0,0,0,0,0,0,0,0,0,0] t

private theorem rightAt0 : ∀ t : Axis, right ix 0 t = rightTable 0 t :=
  by decide +kernel

private theorem rightAt1 : ∀ t : Axis, right ix 1 t = rightTable 1 t :=
  by decide +kernel

private theorem rightAt2 : ∀ t : Axis, right ix 2 t = rightTable 2 t :=
  by decide +kernel

private theorem rightAt3 : ∀ t : Axis, right ix 3 t = rightTable 3 t :=
  by decide +kernel

private theorem rightAt4 : ∀ t : Axis, right ix 4 t = rightTable 4 t :=
  by decide +kernel

private theorem rightAt5 : ∀ t : Axis, right ix 5 t = rightTable 5 t :=
  by decide +kernel

private theorem rightAt6 : ∀ t : Axis, right ix 6 t = rightTable 6 t :=
  by decide +kernel

private theorem rightAt7 : ∀ t : Axis, right ix 7 t = rightTable 7 t :=
  by decide +kernel

private theorem rightAt8 : ∀ t : Axis, right ix 8 t = rightTable 8 t :=
  by decide +kernel

private theorem rightAt9 : ∀ t : Axis, right ix 9 t = rightTable 9 t :=
  by decide +kernel

private theorem rightAt10 : ∀ t : Axis, right ix 10 t = rightTable 10 t :=
  by decide +kernel

private theorem rightAt11 : ∀ t : Axis, right ix 11 t = rightTable 11 t :=
  by decide +kernel

private theorem rightAt12 : ∀ t : Axis, right ix 12 t = rightTable 12 t :=
  by decide +kernel

private theorem rightAt13 : ∀ t : Axis, right ix 13 t = rightTable 13 t :=
  by decide +kernel

private theorem rightAt14 : ∀ t : Axis, right ix 14 t = rightTable 14 t :=
  by decide +kernel

private theorem rightAt15 : ∀ t : Axis, right ix 15 t = rightTable 15 t :=
  by decide +kernel

private theorem rightAt16 : ∀ t : Axis, right ix 16 t = rightTable 16 t :=
  by decide +kernel

private theorem rightAt17 : ∀ t : Axis, right ix 17 t = rightTable 17 t :=
  by decide +kernel

private theorem rightAt18 : ∀ t : Axis, right ix 18 t = rightTable 18 t :=
  by decide +kernel

private theorem rightAt19 : ∀ t : Axis, right ix 19 t = rightTable 19 t :=
  by decide +kernel

private theorem rightAt20 : ∀ t : Axis, right ix 20 t = rightTable 20 t :=
  by decide +kernel

private theorem rightAt21 : ∀ t : Axis, right ix 21 t = rightTable 21 t :=
  by decide +kernel

private theorem right_eq : right ix = rightTable := by
  funext j t
  rcases First.labels j with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rightAt0 t
  · exact rightAt1 t
  · exact rightAt2 t
  · exact rightAt3 t
  · exact rightAt4 t
  · exact rightAt5 t
  · exact rightAt6 t
  · exact rightAt7 t
  · exact rightAt8 t
  · exact rightAt9 t
  · exact rightAt10 t
  · exact rightAt11 t
  · exact rightAt12 t
  · exact rightAt13 t
  · exact rightAt14 t
  · exact rightAt15 t
  · exact rightAt16 t
  · exact rightAt17 t
  · exact rightAt18 t
  · exact rightAt19 t
  · exact rightAt20 t
  · exact rightAt21 t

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

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide.Guard01
end
