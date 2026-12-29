module

public import Order25Profile00001RawRanks
import Mathlib.Algebra.Field.ZMod

/-! Recover the matrix rank from the elimination data for profile 00001. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster

open Order25.RowIncidence.Schur (Stage)
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- The 25 phase coordinates indexed first by fibre and then by row. -/
abbrev RowLabel := Fin 25
/-- The 20 gauge generators followed by the 25 columns of the permutation minus identity. -/
abbrev ColumnLabel := Fin 45

/-- One elimination pivot with its inverse and the nonzero rows after elimination. -/
structure FlatStep where
  /-- The row index, column index and multiplicative inverse of the pivot. -/
  pivot : RowLabel × ColumnLabel × F
  /-- The nonzero rows after elimination, each encoded by a row index and 45 field digits. -/
  rows : List (RowLabel × String)

/-- A rank calculation for one of the sixteen stabilizer elements of profile 00001. -/
structure Flat00001 where
  /-- The index of the substitution among the sixteen stabilizer elements. -/
  ticket : Fin 16
  /-- The profile index, equal to one for the word 00001. -/
  profile : Fin 10
  /-- The images of the five row labels in order from zero to four. -/
  actor : Fin 5 → F
  /-- The coefficient of k in the affine change of fibre. -/
  a : F
  /-- The image of fibre zero under the affine change. -/
  b : F
  /-- The elimination sequence for the combined gauge and permutation matrix. -/
  steps : List FlatStep

/-- Each stored digit must represent an element of the field, from 0 through 4. -/
@[expose] def goodDigit (c : Char) : Bool :=
  decide ('0'.toNat ≤ c.toNat ∧ c.toNat ≤ '4'.toNat)

/-- A stored nonzero row has exactly 45 field digits with at least one nonzero digit. -/
@[expose] def goodRow (x : RowLabel × String) : Bool :=
  let d := x.2.toList
  decide (d.length = 45) && d.all goodDigit && d.any (fun c => c != '0')

/-- The sparse list uses each row index at most once and stores only valid nonzero rows. -/
@[expose] def RowFormat (rows : List (RowLabel × String)) : Prop :=
  (rows.map Prod.fst).Nodup ∧ rows.all goodRow = true

/-- Read the first matching row as characters, with the empty list for a missing row. -/
@[expose] def findRow (i : RowLabel) : List (RowLabel × String) → List Char
  | [] => []
  | (j,x)::xs => if i = j then x.toList else findRow i xs

/-- Read one field element from a string of digits, with zero for an absent digit. -/
@[expose] def digitAt (d : List Char) (j : ColumnLabel) : F :=
  ((d.getD j.val '0').toNat - '0'.toNat : ℕ)

/-- Recover the full matrix over the field of five elements by filling absent rows with zeros. -/
@[expose] def readRows (rows : List (RowLabel × String)) : Matrix RowLabel ColumnLabel F :=
  Matrix.of fun i j => digitAt (findRow i rows) j

/-- Combine a pivot and its inverse with the decoded residual matrix. -/
@[expose] def readFlatStep (p : FlatStep) : Stage F RowLabel ColumnLabel :=
  (p.pivot.1,p.pivot.2.1,p.pivot.2.2,readRows p.rows)

/-- The profile, row images, affine map and pivot order match the specified calculation. -/
@[expose] def sameTicket (x : Flat00001) (i : Fin 16) : Prop :=
  let t := tickets00001 i
  x.ticket = i ∧ x.profile = 1 ∧
  (∀ s : Fin 5, x.actor s = t.rowMap s) ∧
  x.a = t.scale ∧ x.b = t.shift ∧ x.steps.map FlatStep.pivot = t.pivots

/-- Each entry in row i is the original entry minus the scaled pivot-row contribution. -/
@[expose] def StepRow (A : Matrix RowLabel ColumnLabel F)
    (p : FlatStep) (i : RowLabel) : Prop :=
  let digits := findRow i p.rows
  let r := p.pivot.1
  let c := p.pivot.2.1
  let z := p.pivot.2.2
  let col := A i c
  ∀ j : ColumnLabel, digitAt digits j = A i j-(A r j*z)*col

/-- The pivot has the specified inverse and the stored rows give its exact Schur complement. -/
@[expose] def StepValid (A : Matrix RowLabel ColumnLabel F) (p : FlatStep) : Prop :=
  RowFormat p.rows ∧
  A p.pivot.1 p.pivot.2.1*p.pivot.2.2=1 ∧ ∀ i : RowLabel, StepRow A p i

/-- The listed pivots successively produce the stated residual matrices and finish at zero. -/
@[expose] def FlatChecked (A : Matrix RowLabel ColumnLabel F) :
    List FlatStep → Prop
  | [] => ∀ i j, A i j = 0
  | p::ps => StepValid A p ∧ FlatChecked (readRows p.rows) ps

theorem flat_sound (A : Matrix RowLabel ColumnLabel F) (ps : List FlatStep)
    (h : FlatChecked A ps) : _root_.Order25.RowIncidence.Schur.Checked A (ps.map readFlatStep) := by
  induction ps generalizing A with
  | nil => exact h
  | cons p ps ih =>
      change StepValid A p ∧ FlatChecked (readRows p.rows) ps at h
      change A p.pivot.1 p.pivot.2.1*p.pivot.2.2=1 ∧
        (∀ i j, readRows p.rows i j =
            _root_.Order25.RowIncidence.Schur.cut A p.pivot.1 p.pivot.2.1 p.pivot.2.2 i j) ∧
        _root_.Order25.RowIncidence.Schur.Checked (readRows p.rows) (ps.map readFlatStep)
      exact ⟨h.1.2.1,fun i j => h.1.2.2 i j,ih _ h.2⟩

theorem flat_rank00001 (x : Flat00001) (i : Fin 16) (hx : sameTicket x i)
    (h : FlatChecked (rawGauge00001 (tickets00001 i)) x.steps) :
    (rawGauge00001 (tickets00001 i)).rank = (tickets00001 i).pivots.length := by
  apply ticket_rank00001 i (x.steps.map readFlatStep)
  · change (x.steps.map readFlatStep).map readPivot = (tickets00001 i).pivots
    rw [List.map_map]
    exact hx.2.2.2.2.2
  · exact flat_sound _ _ h

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity.Roster
end
