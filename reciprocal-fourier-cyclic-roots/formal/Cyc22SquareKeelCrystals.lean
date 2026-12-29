module

public import Cyc22SquareKeelQuartets

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Loose

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair

/-- Seven values other than 0 and the three nonzero short keys. -/
@[expose] def spare (r : Fin 12) (i : Fin 7) : Key :=
  match r.val with
  | 0 =>
    match i.val with
    | 0 => 4
    | 1 => 5
    | 2 => 6
    | 3 => 7
    | 4 => 8
    | 5 => 9
    | _ => 10
  | 1 =>
    match i.val with
    | 0 => 3
    | 1 => 5
    | 2 => 6
    | 3 => 7
    | 4 => 8
    | 5 => 9
    | _ => 10
  | 2 =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 6
    | 3 => 7
    | 4 => 8
    | 5 => 9
    | _ => 10
  | 3 =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 5
    | 3 => 6
    | 4 => 8
    | 5 => 9
    | _ => 10
  | 4 =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 5
    | 3 => 6
    | 4 => 7
    | 5 => 9
    | _ => 10
  | 5 =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 5
    | 3 => 6
    | 4 => 7
    | 5 => 8
    | _ => 10
  | 6 =>
    match i.val with
    | 0 => 3
    | 1 => 4
    | 2 => 5
    | 3 => 6
    | 4 => 7
    | 5 => 8
    | _ => 9
  | 7 =>
    match i.val with
    | 0 => 2
    | 1 => 5
    | 2 => 6
    | 3 => 7
    | 4 => 8
    | 5 => 9
    | _ => 10
  | 8 =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 6
    | 3 => 7
    | 4 => 8
    | 5 => 9
    | _ => 10
  | 9 =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 5
    | 3 => 6
    | 4 => 7
    | 5 => 9
    | _ => 10
  | 10 =>
    match i.val with
    | 0 => 2
    | 1 => 4
    | 2 => 5
    | 3 => 6
    | 4 => 7
    | 5 => 8
    | _ => 9
  | _ =>
    match i.val with
    | 0 => 2
    | 1 => 3
    | 2 => 4
    | 3 => 6
    | 4 => 8
    | 5 => 9
    | _ => 10

/-- One of thirty-five plans using three spare entries for the selected mark. -/
@[expose] def crystal (r : Fin 12) (i : Fin 35) : Plan :=
  match i.val with
  | 0 => ⟨some r,spare r 0,spare r 1,spare r 2,0⟩
  | 1 => ⟨some r,spare r 0,spare r 1,spare r 3,0⟩
  | 2 => ⟨some r,spare r 0,spare r 1,spare r 4,0⟩
  | 3 => ⟨some r,spare r 0,spare r 1,spare r 5,0⟩
  | 4 => ⟨some r,spare r 0,spare r 1,spare r 6,0⟩
  | 5 => ⟨some r,spare r 0,spare r 2,spare r 3,0⟩
  | 6 => ⟨some r,spare r 0,spare r 2,spare r 4,0⟩
  | 7 => ⟨some r,spare r 0,spare r 2,spare r 5,0⟩
  | 8 => ⟨some r,spare r 0,spare r 2,spare r 6,0⟩
  | 9 => ⟨some r,spare r 0,spare r 3,spare r 4,0⟩
  | 10 => ⟨some r,spare r 0,spare r 3,spare r 5,0⟩
  | 11 => ⟨some r,spare r 0,spare r 3,spare r 6,0⟩
  | 12 => ⟨some r,spare r 0,spare r 4,spare r 5,0⟩
  | 13 => ⟨some r,spare r 0,spare r 4,spare r 6,0⟩
  | 14 => ⟨some r,spare r 0,spare r 5,spare r 6,0⟩
  | 15 => ⟨some r,spare r 1,spare r 2,spare r 3,0⟩
  | 16 => ⟨some r,spare r 1,spare r 2,spare r 4,0⟩
  | 17 => ⟨some r,spare r 1,spare r 2,spare r 5,0⟩
  | 18 => ⟨some r,spare r 1,spare r 2,spare r 6,0⟩
  | 19 => ⟨some r,spare r 1,spare r 3,spare r 4,0⟩
  | 20 => ⟨some r,spare r 1,spare r 3,spare r 5,0⟩
  | 21 => ⟨some r,spare r 1,spare r 3,spare r 6,0⟩
  | 22 => ⟨some r,spare r 1,spare r 4,spare r 5,0⟩
  | 23 => ⟨some r,spare r 1,spare r 4,spare r 6,0⟩
  | 24 => ⟨some r,spare r 1,spare r 5,spare r 6,0⟩
  | 25 => ⟨some r,spare r 2,spare r 3,spare r 4,0⟩
  | 26 => ⟨some r,spare r 2,spare r 3,spare r 5,0⟩
  | 27 => ⟨some r,spare r 2,spare r 3,spare r 6,0⟩
  | 28 => ⟨some r,spare r 2,spare r 4,spare r 5,0⟩
  | 29 => ⟨some r,spare r 2,spare r 4,spare r 6,0⟩
  | 30 => ⟨some r,spare r 2,spare r 5,spare r 6,0⟩
  | 31 => ⟨some r,spare r 3,spare r 4,spare r 5,0⟩
  | 32 => ⟨some r,spare r 3,spare r 4,spare r 6,0⟩
  | 33 => ⟨some r,spare r 3,spare r 5,spare r 6,0⟩
  | _ => ⟨some r,spare r 4,spare r 5,spare r 6,0⟩

theorem crystal_cases : ∀ i : Fin 35, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨
  i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨
  i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 := by decide

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
