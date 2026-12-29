module

public import RFT31LiteralLabels
public import RFT31ThreeCountsIndex

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60

/-- Multiplicities at a specified unit, read on both ordered shores. -/
abbrev slots (k d : Fin 12) : Triple :=
  match k.val with
  | 0 => match d.val with
    | 0 | 1 | 4 | 7 | 10 | 11 => (2,2,1)
    | _ => (0,0,1)
  | 1 => match d.val with
    | 1 | 10 => (2,1,0)
    | 3 | 8 => (2,0,0)
    | 0 | 4 | 7 | 11 => (1,1,0)
    | _ => (1,0,0)
  | 2 => match d.val with
    | 2 | 9 => (2,1,0)
    | 3 | 8 => (4,1,0)
    | 0 | 4 | 7 | 11 => (2,0,0)
    | _ => (3,0,0)
  | 3 => match d.val with
    | 0 | 11 => (1,0,0)
    | 1 | 10 => (2,1,0)
    | 4 | 7 => (0,1,0)
    | _ => (0,0,0)
  | 4 => match d.val with
    | 2 | 9 => (2,1,0)
    | 3 | 5 | 6 | 8 => (0,1,0)
    | _ => (0,0,0)
  | 5 => match d.val with
    | 2 | 9 => (2,1,0)
    | 5 | 6 => (0,1,0)
    | _ => (0,0,0)
  | 6 => match d.val with
    | 0 | 11 => (1,0,0)
    | 1 | 10 => (2,0,0)
    | _ => (0,0,0)
  | 7 => match d.val with
    | 0 | 1 | 4 | 7 | 10 | 11 => (2,0,1)
    | _ => (0,0,1)
  | 8 => match d.val with
    | 0 | 1 | 4 | 7 | 10 | 11 => (0,2,0)
    | _ => (0,0,1)
  | 9 => (0,1,0)
  | 10 => match d.val with
    | 0 | 1 | 4 | 7 | 10 | 11 => (0,0,0)
    | _ => (0,0,1)
  | 11 => (0,0,0)
  | _ => (0,0,0)

/-- Predicted triple of counts for the selected leader. -/
abbrev expected (k : Fin 12) : Triple :=
  match k.val with
  | 0 => (12,12,12)
  | 1 => (16,6,0)
  | 2 => (32,4,0)
  | 3 => (6,4,0)
  | 4 => (4,6,0)
  | 5 => (4,4,0)
  | 6 => (6,0,0)
  | 7 => (12,0,12)
  | 8 => (0,12,6)
  | 9 => (0,12,0)
  | 10 => (0,0,6)
  | 11 => (0,0,0)
  | _ => (0,0,0)

/-- Computed triple for a leader and unit lag agrees with its table entry. -/
abbrev confirms (k d : Fin 12) : Prop :=
  probe (indexedStart (leader k)) (unitAt d) = slots k d

/-- Split on a small abstract predicate before supplying the full lag computation. -/
theorem twelve_cases (P : Fin 12 → Prop)
    (h00 : P 0) (h01 : P 1) (h02 : P 2) (h03 : P 3)
    (h04 : P 4) (h05 : P 5) (h06 : P 6) (h07 : P 7)
    (h08 : P 8) (h09 : P 9) (h10 : P 10) (h11 : P 11)
    (d : Fin 12) : P d := by
  fin_cases d
  · exact h00
  · exact h01
  · exact h02
  · exact h03
  · exact h04
  · exact h05
  · exact h06
  · exact h07
  · exact h08
  · exact h09
  · exact h10
  · exact h11

theorem addSlots (k : Fin 12) : (∑ d : Fin 12, slots k d) = expected k := by
  fin_cases k <;> decide

theorem separateScores : ∀ i j : Fin 12, expected i = expected j → i = j := by decide

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.ThreeCounts
