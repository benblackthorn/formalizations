module

public import Cyc22PrimeField
public import Cyc22LengthTerms

public section

/- Ordered masks of THREE-JOIN, with true shifted columns in the last four cases. -/
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
open scoped BigOperators Classical

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis
/-- Indices of the eight triple configurations. -/
abbrev Index := Fin 8
/-- Ordered pair of residues for a triple configuration. -/
abbrev Dyad := Axis × Axis
/-- Ordered triple of residues for a triple configuration. -/
abbrev Triad := Axis × Axis × Axis

/-- Dyad giving the extra odd row keys in the triple family. -/
@[expose] def P (i : Index) : Dyad :=
  match i.val with
  | 0 => (4,9)
  | 1 => (3,5)
  | 2 => (5,7)
  | 3 => (3,4)
  | 4 => (2,9)
  | 5 => (2,9)
  | 6 => (9,4)
  | _ => (2,4)

/-- Dyad giving the extra even row exclusions in the triple family. -/
@[expose] def Q (i : Index) : Dyad :=
  match i.val with
  | 0 => (2,8)
  | 1 => (0,9)
  | 2 => (0,8)
  | 3 => (5,6)
  | 4 => (4,7)
  | 5 => (4,7)
  | 6 => (2,7)
  | _ => (9,7)

/-- Triad of odd column keys in the triple family. -/
@[expose] def I (i : Index) : Triad :=
  match i.val with
  | 4 => (10,8,7)
  | 5 => (8,4,2)
  | 6 => (6,0,8)
  | 7 => (4,7,3)
  | _ => (1,2,8)

/-- Triad of excluded even column keys in the triple family. -/
@[expose] def J (i : Index) : Triad :=
  match i.val with
  | 1 => (6,7,9)
  | 2 => (6,7,9)
  | 4 => (6,1,4)
  | 6 => (2,4,5)
  | 7 => (8,5,9)
  | _ => (0,5,6)

/-- Middle set consisting of one and ten with zero added in the last five cases. -/
@[expose] def M (i : Index) : Finset Axis :=
  if i.val < 3 then {1,10} else {0,1,10}

/-- Underlying set of residues of a dyad. -/
@[expose] def pair (p : Dyad) : Finset Axis := {p.1,p.2}
/-- Underlying set of residues of a triad. -/
@[expose] def triple (t : Triad) : Finset Axis := {t.1,t.2.1,t.2.2}

/-- Triple row support with odd keys in P or M and even keys outside Q and M. -/
@[expose] def A (i : Index) : Finset G := Finset.univ.filter (fun k =>
  if k.val % 2 = 1 then (k.val : Axis) ∈ (pair (P i) ∪ M i)
  else (k.val : Axis) ∉ (pair (Q i) ∪ M i))

/-- Triple column support with odd keys in I and even keys outside J. -/
@[expose] def V (i : Index) : Finset G := Finset.univ.filter (fun k =>
  if k.val % 2 = 1 then (k.val : Axis) ∈ triple (I i)
  else (k.val : Axis) ∉ triple (J i))

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
