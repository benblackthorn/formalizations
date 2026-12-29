module

public import Cyc22PrimeField
public import Cyc22LengthTerms

public section

/- B, F, A1, B1, D (in this order), transposed for a four-row solve.
   The displayed original order is (V,A), not (A,V). -/
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
open scoped BigOperators Classical

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis
/-- Index set of the five explicit configurations. -/
abbrev Index := Fin 5
/-- Ordered list of four residues on the axis. -/
abbrev Quad := Axis × Axis × Axis × Axis
/-- Ordered list of five residues on the axis. -/
abbrev Quint := Axis × Axis × Axis × Axis × Axis

/-- Four odd-layer residues for the first support. -/
@[expose] def P (i : Index) : Quad :=
  match i.val with
  | 0 => (0,3,9,10)
  | 1 => (1,5,7,9)
  | 2 => (0,3,9,10)
  | _ => (3,5,6,8)

/-- Four excluded even-layer residues for the first support. -/
@[expose] def Q (i : Index) : Quad :=
  match i.val with
  | 0 => (1,2,5,7)
  | 1 => (0,2,3,10)
  | 2 => (4,5,6,7)
  | _ => (2,4,7,9)

/-- Five odd-layer residues for the second support. -/
@[expose] def I (i : Index) : Quint :=
  match i.val with
  | 2 => (5,6,0,1,10)
  | 4 => (3,5,1,2,8)
  | _ => (2,9,0,1,10)

/-- Five excluded even-layer residues for the second support. -/
@[expose] def J (i : Index) : Quint :=
  match i.val with
  | 2 => (9,7,0,1,10)
  | 3 => (6,8,0,1,10)
  | 4 => (7,10,1,2,8)
  | _ => (4,7,0,1,10)

/-- Underlying set of the four listed residues. -/
@[expose] def quad (p : Quad) : Finset Axis := {p.1,p.2.1,p.2.2.1,p.2.2.2}
/-- Underlying set of the five listed residues. -/
@[expose] def quint (t : Quint) : Finset Axis := {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2}

/-- Support with odd residues in P and even residues outside Q. -/
@[expose] def A (i : Index) : Finset G := Finset.univ.filter (fun k =>
  if k.val % 2 = 1 then (k.val : Axis) ∈ quad (P i)
  else (k.val : Axis) ∉ quad (Q i))

/-- Support with odd residues in I and even residues outside J. -/
@[expose] def V (i : Index) : Finset G := Finset.univ.filter (fun k =>
  if k.val % 2 = 1 then (k.val : Axis) ∈ quint (I i)
  else (k.val : Axis) ∉ quint (J i))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
