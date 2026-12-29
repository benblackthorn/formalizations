module

public import Cyc22SquareKeelSilhouette

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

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

/-- The common high key is actual zero, inserted by reed. -/
@[expose] def wet (i : Fin 30) : Voucher :=
  match i.val with
  | 0 => (⟨some 1,3,5,7,0⟩,⟨3,5,6,8⟩)
  | 1 => (⟨some 1,6,8,10,0⟩,⟨3,5,6,8⟩)
  | 2 => (⟨some 2,3,6,8,0⟩,⟨4,5,6,7⟩)
  | 3 => (⟨some 2,3,7,10,0⟩,⟨3,4,7,8⟩)
  | 4 => (⟨some 3,4,5,6,0⟩,⟨3,5,6,8⟩)
  | 5 => (⟨some 4,4,5,10,0⟩,⟨2,3,8,9⟩)
  | 6 => (⟨some 5,4,6,8,0⟩,⟨3,4,7,8⟩)
  | 7 => (⟨some 5,5,6,8,0⟩,⟨4,5,6,7⟩)
  | 8 => (⟨some 5,6,8,10,0⟩,⟨3,5,6,8⟩)
  | 9 => (⟨some 6,3,7,9,0⟩,⟨2,3,8,9⟩)
  | 10 => (⟨some 7,2,5,9,0⟩,⟨2,4,7,9⟩)
  | 11 => (⟨some 7,5,6,9,0⟩,⟨2,4,7,9⟩)
  | 12 => (⟨some 7,5,7,9,0⟩,⟨2,4,7,9⟩)
  | 13 => (⟨some 7,5,8,9,0⟩,⟨1,4,7,10⟩)
  | 14 => (⟨some 7,5,8,9,0⟩,⟨2,4,7,9⟩)
  | 15 => (⟨some 7,5,8,9,0⟩,⟨2,5,6,9⟩)
  | 16 => (⟨some 7,5,9,10,0⟩,⟨2,4,7,9⟩)
  | 17 => (⟨some 8,2,4,9,0⟩,⟨2,4,7,9⟩)
  | 18 => (⟨some 8,4,6,9,0⟩,⟨2,4,7,9⟩)
  | 19 => (⟨some 8,4,7,9,0⟩,⟨2,4,7,9⟩)
  | 20 => (⟨some 8,4,8,9,0⟩,⟨2,4,7,9⟩)
  | 21 => (⟨some 8,4,9,10,0⟩,⟨2,4,7,9⟩)
  | 22 => (⟨some 9,2,4,9,0⟩,⟨2,5,6,9⟩)
  | 23 => (⟨some 9,2,7,10,0⟩,⟨4,5,6,7⟩)
  | 24 => (⟨some 10,2,4,6,0⟩,⟨3,5,6,8⟩)
  | 25 => (⟨some 10,4,5,6,0⟩,⟨4,5,6,7⟩)
  | 26 => (⟨some 10,4,6,7,0⟩,⟨2,3,8,9⟩)
  | 27 => (⟨some 10,4,6,8,0⟩,⟨2,5,6,9⟩)
  | 28 => (⟨some 11,3,4,6,0⟩,⟨0,2,4,5⟩)
  | _ => (⟨some 11,3,4,6,0⟩,⟨0,6,7,9⟩)

/-- Marked side number read from a wet plan with default zero. -/
@[expose] def dye (i : Fin 30) : Fin 12 := (wet i).1.side.getD 0

/-- Triple of the two profile sets and the test quadruple as a set. -/
@[expose] def observe (x : Voucher) :=
  (x.1.profile.M,x.1.profile.N,x.2.keys)

/-- Vanishing of every integer coefficient of the literal test at a voucher. -/
@[expose] def exactBins (x : Voucher) : Prop := ∀ t : Key,literal x.1.profile x.2 t=0

set_option synthInstance.maxSize 4096 in
theorem dry_cases : ∀ i : Fin 84, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨
  i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨
  i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨ i=38 ∨
  i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨ i=52 ∨
  i=53 ∨ i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=60 ∨ i=61 ∨ i=62 ∨ i=63 ∨ i=64 ∨ i=65 ∨ i=66 ∨
  i=67 ∨ i=68 ∨ i=69 ∨ i=70 ∨ i=71 ∨ i=72 ∨ i=73 ∨ i=74 ∨ i=75 ∨ i=76 ∨ i=77 ∨ i=78 ∨ i=79 ∨ i=80 ∨
  i=81 ∨ i=82 ∨ i=83 := by decide

theorem wet_cases : ∀ i : Fin 30, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨
  i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨
  i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 := by decide

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
