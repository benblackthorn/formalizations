module

public import Cyc22PrimeField
public import Cyc22LengthTerms

public section

/- Ordered physical masks for the seven pairs of width-two marks.
   First projection = row A, second = column V. Neither is a zero-mask transform. -/
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
open scoped BigOperators Classical

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis
/-- Seven narrow cases with a Boolean choice of variant. -/
abbrev Index := Fin 7 × Bool

/-- Middle set assigned to the selected narrow case and variant. -/
@[expose] def M (i : Index) : Finset Axis :=
  match i.1.val with
  | 0 => if i.2 then {10,7} else {2,5}
  | 1 => if i.2 then {10,5} else {2,7}
  | 2 => if i.2 then {10,8,6} else {2,4,6}
  | 3 => if i.2 then {10,4,6} else {2,8,6}
  | 4 => if i.2 then {8,4,7} else {4,8,5}
  | 5 => if i.2 then {10,2,9,8} else {2,10,3,4}
  | _ => {2,10,5,7}

/-- Ordered pair of even-layer holes for the narrow configuration. -/
@[expose] def holes (i : Index) : Axis × Axis :=
  match i.1.val with
  | 0 => if i.2 then (5,7) else (3,9)
  | 1 => if i.2 then (2,10) else (4,8)
  | 2 => if i.2 then (4,8) else (2,10)
  | 3 => if i.2 then (9,3) else (7,5)
  | 4 => if i.2 then (4,8) else (2,10)
  | 5 => if i.2 then (5,7) else (3,9)
  | _ => if i.2 then (8,9) else (3,4)

/-- Underlying set of the two even-layer holes. -/
@[expose] def H (i : Index) : Finset Axis := {(holes i).1,(holes i).2}

/-- Narrow row support with zero added on the odd layer and one excluded on the even layer. -/
@[expose] def A (i : Index) : Finset G := Finset.univ.filter (fun j =>
  if j.val % 2 = 1 then (j.val : Axis) ∈ insert 0 (M i)
  else (j.val : Axis) ∉ insert 1 (M i))

/-- Narrow column support with odd keys zero and one and two even holes. -/
@[expose] def V (i : Index) : Finset G := Finset.univ.filter (fun j =>
  if j.val % 2 = 1 then (j.val : Axis) ∈ ({0,1} : Finset Axis)
  else (j.val : Axis) ∉ H i)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
