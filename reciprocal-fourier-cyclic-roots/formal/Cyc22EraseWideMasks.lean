module

public import Cyc22EraseTripleMasks
public import Cyc22EraseFiveMasks
public import Cyc22PrimeField

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
  renaming triple → triad

/- The eleven moving (4,3) tickets, then the three (2,3) tickets transposed.
   Majority bits are zero; these are the literal uncentered physical labels. -/
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide
open scoped BigOperators Classical

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis
/-- Indices of the fourteen wide configurations. -/
abbrev Index := Fin 14
export Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple (Triad)
export Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five (Quad)
/-- Triad giving the extra odd row keys in the wide family. -/
@[expose] def P (i : Index) : Triad :=
  match i.val with
  | 0 => (0,3,5)
  | 1 => (0,4,6)
  | 2 => (2,6,9)
  | 3 => (4,7,9)
  | 4 => (3,8,9)
  | 5 => (0,2,6)
  | 6 => (2,7,9)
  | 7 => (3,4,9)
  | 8 => (3,6,7)
  | 9 => (5,6,9)
  | 10 => (4,6,9)
  | 11 => (2,4,6)
  | 12 => (2,5,9)
  | _ => (7,8,9)

/-- Triad giving the extra even row exclusions in the wide family. -/
@[expose] def Q (i : Index) : Triad :=
  match i.val with
  | 0 => (4,7,9)
  | 1 => (2,3,9)
  | 2 => (3,5,7)
  | 3 => (3,6,8)
  | 4 => (4,6,7)
  | 5 => (3,4,9)
  | 6 => (3,5,6)
  | 7 => (6,7,8)
  | 8 => (4,8,9)
  | 9 => (2,3,7)
  | 10 => (0,2,3)
  | 11 => (0,3,9)
  | 12 => (3,6,7)
  | _ => (3,4,6)

/-- Quadruple of odd column keys in the wide family. -/
@[expose] def I (i : Index) : Quad :=
  if i.val < 5 then (2,3,8,9)
  else if i.val < 9 then (2,4,7,9)
  else if i.val = 9 then (2,5,6,9)
  else if i.val = 10 then (4,5,6,7)
  else (5,6,1,10)

/-- Quadruple of excluded even column keys in the wide family. -/
@[expose] def J (i : Index) : Quad :=
  if i.val < 5 then (4,5,6,7)
  else if i.val < 9 then (3,5,6,8)
  else if i.val = 9 then (3,4,7,8)
  else if i.val = 10 then (0,3,9,10)
  else (5,6,2,9)

/-- Common middle pair of residues one and ten in the wide family. -/
@[expose] def M : Finset Axis := {1,10}

export Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five (quad)
/-- Wide row support with odd keys in P or M and even keys outside Q and M. -/
@[expose] def A (i : Index) : Finset G := Finset.univ.filter (fun k =>
  if k.val % 2 = 1 then (k.val : Axis) ∈ (triad (P i) ∪ M)
  else (k.val : Axis) ∉ (triad (Q i) ∪ M))

/-- Wide column support with odd keys in I and even keys outside J. -/
@[expose] def V (i : Index) : Finset G := Finset.univ.filter (fun k =>
  if k.val % 2 = 1 then (k.val : Axis) ∈ quad (I i)
  else (k.val : Axis) ∉ quad (J i))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide
