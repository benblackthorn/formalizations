module

public import Cyc22EraseLiveTwinDouble

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
  renaming K → Rim

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Deck (Suit Fields)
open Tern (Three)

/-- Table slot with exchange flag, suit choice and test position. -/
structure Stop where
  /-- Rim and split identifying the exceptional stop. -/
  t : Slot
  /-- Flag for exchanging the two pairs of a twin row. -/
  turn : Bool
  /-- Flag selecting the two suits to use for a stop. -/
  skew : Bool
  /-- Test key of the exceptional twin configuration. -/
  x : Key

/-- Thirteen explicitly listed twin stops. -/
@[expose] def stop (j : Fin 13) : Stop :=
  match j.val with
  | 0 => ⟨(1,1),false,false,6⟩
  | 1 => ⟨(2,1),false,false,8⟩
  | 2 => ⟨(8,0),false,false,3⟩
  | 3 => ⟨(10,0),false,false,5⟩
  | 4 => ⟨(3,0),false,false,0⟩
  | 5 => ⟨(3,0),false,true,0⟩
  | 6 => ⟨(3,0),true,false,0⟩
  | 7 => ⟨(4,0),false,false,4⟩
  | 8 => ⟨(4,0),false,true,4⟩
  | 9 => ⟨(5,0),false,false,7⟩
  | 10 => ⟨(5,0),false,true,7⟩
  | 11 => ⟨(6,0),false,false,5⟩
  | _ => ⟨(7,0),false,false,6⟩

/-- Twin row at the indicated slot after the prescribed pair exchange. -/
@[expose] def Stop.row (s : Stop) : Row :=
  let a := table s.t
  if s.turn then ⟨a.r,a.p,a.m⟩ else a

/-- First suit selected by the skew flag. -/
@[expose] def Stop.i (s : Stop) : Suit :=
  if s.skew then ⟨0,5,10,7⟩ else ⟨3,4,7,8⟩

/-- Second suit selected by the skew flag. -/
@[expose] def Stop.h (s : Stop) : Suit :=
  if s.skew then ⟨3,4,6,9⟩ else ⟨2,5,6,9⟩

/-- Triple formed by avoiding the test key in the absent pair and adding two middle keys. -/
@[expose] def Stop.anchor (s : Stop) : Three :=
  let a := s.row
  ⟨if s.x = a.r.a then a.r.b else a.r.a, a.m.b, a.m.c⟩

/-- Pivot and gap conditions for rejecting a stop with distinct first suit entries. -/
abbrev Reject (s : Stop) : Prop :=
  s.i.Proper ∧ Pivot s.row s.i s.h ∧
    (NarrowGap s.row s.i s.h s.x ∨ DoubleGap s.row s.i s.h s.x s.row.m.a s.anchor)

theorem failure_cert : ∀ j : Fin 13, Reject (stop j) := by
  intro j
  have labels : ∀ k : Fin 13, k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨
      k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by decide
  rcases labels j with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem stationary {q : ℂ} {X Y : Finset G} (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (j : Fin 13) (sh : Shape X (stop j).row)
    (slots : Fields Y (stop j).i (stop j).h) : False := by
  obtain ⟨h,w,line⟩ := live.2.2.2
  obtain ⟨f,p,miss|both⟩ := failure_cert j
  · exact missing_short hq line sh slots f p miss
  · exact missing_both hq line sh slots f p both

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
