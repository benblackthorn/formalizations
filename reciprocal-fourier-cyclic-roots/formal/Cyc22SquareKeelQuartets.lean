module

public import Cyc22SquareKeelSamples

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

/-- All sorted four-subsets of F₁₁ ∖ {±1}, without a singularity check. -/
@[expose] def quartz (i : Fin 126) : Plan :=
  match i.val with
  | 0 => ⟨none,0,2,3,4⟩
  | 1 => ⟨none,0,2,3,5⟩
  | 2 => ⟨none,0,2,3,6⟩
  | 3 => ⟨none,0,2,3,7⟩
  | 4 => ⟨none,0,2,3,8⟩
  | 5 => ⟨none,0,2,3,9⟩
  | 6 => ⟨none,0,2,4,5⟩
  | 7 => ⟨none,0,2,4,6⟩
  | 8 => ⟨none,0,2,4,7⟩
  | 9 => ⟨none,0,2,4,8⟩
  | 10 => ⟨none,0,2,4,9⟩
  | 11 => ⟨none,0,2,5,6⟩
  | 12 => ⟨none,0,2,5,7⟩
  | 13 => ⟨none,0,2,5,8⟩
  | 14 => ⟨none,0,2,5,9⟩
  | 15 => ⟨none,0,2,6,7⟩
  | 16 => ⟨none,0,2,6,8⟩
  | 17 => ⟨none,0,2,6,9⟩
  | 18 => ⟨none,0,2,7,8⟩
  | 19 => ⟨none,0,2,7,9⟩
  | 20 => ⟨none,0,2,8,9⟩
  | 21 => ⟨none,0,3,4,5⟩
  | 22 => ⟨none,0,3,4,6⟩
  | 23 => ⟨none,0,3,4,7⟩
  | 24 => ⟨none,0,3,4,8⟩
  | 25 => ⟨none,0,3,4,9⟩
  | 26 => ⟨none,0,3,5,6⟩
  | 27 => ⟨none,0,3,5,7⟩
  | 28 => ⟨none,0,3,5,8⟩
  | 29 => ⟨none,0,3,5,9⟩
  | 30 => ⟨none,0,3,6,7⟩
  | 31 => ⟨none,0,3,6,8⟩
  | 32 => ⟨none,0,3,6,9⟩
  | 33 => ⟨none,0,3,7,8⟩
  | 34 => ⟨none,0,3,7,9⟩
  | 35 => ⟨none,0,3,8,9⟩
  | 36 => ⟨none,0,4,5,6⟩
  | 37 => ⟨none,0,4,5,7⟩
  | 38 => ⟨none,0,4,5,8⟩
  | 39 => ⟨none,0,4,5,9⟩
  | 40 => ⟨none,0,4,6,7⟩
  | 41 => ⟨none,0,4,6,8⟩
  | 42 => ⟨none,0,4,6,9⟩
  | 43 => ⟨none,0,4,7,8⟩
  | 44 => ⟨none,0,4,7,9⟩
  | 45 => ⟨none,0,4,8,9⟩
  | 46 => ⟨none,0,5,6,7⟩
  | 47 => ⟨none,0,5,6,8⟩
  | 48 => ⟨none,0,5,6,9⟩
  | 49 => ⟨none,0,5,7,8⟩
  | 50 => ⟨none,0,5,7,9⟩
  | 51 => ⟨none,0,5,8,9⟩
  | 52 => ⟨none,0,6,7,8⟩
  | 53 => ⟨none,0,6,7,9⟩
  | 54 => ⟨none,0,6,8,9⟩
  | 55 => ⟨none,0,7,8,9⟩
  | 56 => ⟨none,2,3,4,5⟩
  | 57 => ⟨none,2,3,4,6⟩
  | 58 => ⟨none,2,3,4,7⟩
  | 59 => ⟨none,2,3,4,8⟩
  | 60 => ⟨none,2,3,4,9⟩
  | 61 => ⟨none,2,3,5,6⟩
  | 62 => ⟨none,2,3,5,7⟩
  | 63 => ⟨none,2,3,5,8⟩
  | 64 => ⟨none,2,3,5,9⟩
  | 65 => ⟨none,2,3,6,7⟩
  | 66 => ⟨none,2,3,6,8⟩
  | 67 => ⟨none,2,3,6,9⟩
  | 68 => ⟨none,2,3,7,8⟩
  | 69 => ⟨none,2,3,7,9⟩
  | 70 => ⟨none,2,3,8,9⟩
  | 71 => ⟨none,2,4,5,6⟩
  | 72 => ⟨none,2,4,5,7⟩
  | 73 => ⟨none,2,4,5,8⟩
  | 74 => ⟨none,2,4,5,9⟩
  | 75 => ⟨none,2,4,6,7⟩
  | 76 => ⟨none,2,4,6,8⟩
  | 77 => ⟨none,2,4,6,9⟩
  | 78 => ⟨none,2,4,7,8⟩
  | 79 => ⟨none,2,4,7,9⟩
  | 80 => ⟨none,2,4,8,9⟩
  | 81 => ⟨none,2,5,6,7⟩
  | 82 => ⟨none,2,5,6,8⟩
  | 83 => ⟨none,2,5,6,9⟩
  | 84 => ⟨none,2,5,7,8⟩
  | 85 => ⟨none,2,5,7,9⟩
  | 86 => ⟨none,2,5,8,9⟩
  | 87 => ⟨none,2,6,7,8⟩
  | 88 => ⟨none,2,6,7,9⟩
  | 89 => ⟨none,2,6,8,9⟩
  | 90 => ⟨none,2,7,8,9⟩
  | 91 => ⟨none,3,4,5,6⟩
  | 92 => ⟨none,3,4,5,7⟩
  | 93 => ⟨none,3,4,5,8⟩
  | 94 => ⟨none,3,4,5,9⟩
  | 95 => ⟨none,3,4,6,7⟩
  | 96 => ⟨none,3,4,6,8⟩
  | 97 => ⟨none,3,4,6,9⟩
  | 98 => ⟨none,3,4,7,8⟩
  | 99 => ⟨none,3,4,7,9⟩
  | 100 => ⟨none,3,4,8,9⟩
  | 101 => ⟨none,3,5,6,7⟩
  | 102 => ⟨none,3,5,6,8⟩
  | 103 => ⟨none,3,5,6,9⟩
  | 104 => ⟨none,3,5,7,8⟩
  | 105 => ⟨none,3,5,7,9⟩
  | 106 => ⟨none,3,5,8,9⟩
  | 107 => ⟨none,3,6,7,8⟩
  | 108 => ⟨none,3,6,7,9⟩
  | 109 => ⟨none,3,6,8,9⟩
  | 110 => ⟨none,3,7,8,9⟩
  | 111 => ⟨none,4,5,6,7⟩
  | 112 => ⟨none,4,5,6,8⟩
  | 113 => ⟨none,4,5,6,9⟩
  | 114 => ⟨none,4,5,7,8⟩
  | 115 => ⟨none,4,5,7,9⟩
  | 116 => ⟨none,4,5,8,9⟩
  | 117 => ⟨none,4,6,7,8⟩
  | 118 => ⟨none,4,6,7,9⟩
  | 119 => ⟨none,4,6,8,9⟩
  | 120 => ⟨none,4,7,8,9⟩
  | 121 => ⟨none,5,6,7,8⟩
  | 122 => ⟨none,5,6,7,9⟩
  | 123 => ⟨none,5,6,8,9⟩
  | 124 => ⟨none,5,7,8,9⟩
  | _ => ⟨none,6,7,8,9⟩

set_option synthInstance.maxSize 8192 in
theorem quartz_cases : ∀ i : Fin 126, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨
  i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨
  i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 ∨ i=35 ∨ i=36 ∨ i=37 ∨
  i=38 ∨ i=39 ∨ i=40 ∨ i=41 ∨ i=42 ∨ i=43 ∨ i=44 ∨ i=45 ∨ i=46 ∨ i=47 ∨ i=48 ∨ i=49 ∨ i=50 ∨ i=51 ∨
  i=52 ∨ i=53 ∨ i=54 ∨ i=55 ∨ i=56 ∨ i=57 ∨ i=58 ∨ i=59 ∨ i=60 ∨ i=61 ∨ i=62 ∨ i=63 ∨ i=64 ∨ i=65 ∨
  i=66 ∨ i=67 ∨ i=68 ∨ i=69 ∨ i=70 ∨ i=71 ∨ i=72 ∨ i=73 ∨ i=74 ∨ i=75 ∨ i=76 ∨ i=77 ∨ i=78 ∨ i=79 ∨
  i=80 ∨ i=81 ∨ i=82 ∨ i=83 ∨ i=84 ∨ i=85 ∨ i=86 ∨ i=87 ∨ i=88 ∨ i=89 ∨ i=90 ∨ i=91 ∨ i=92 ∨ i=93 ∨
  i=94 ∨ i=95 ∨ i=96 ∨ i=97 ∨ i=98 ∨ i=99 ∨ i=100 ∨ i=101 ∨ i=102 ∨ i=103 ∨ i=104 ∨ i=105 ∨ i=106 ∨
  i=107 ∨ i=108 ∨ i=109 ∨ i=110 ∨ i=111 ∨ i=112 ∨ i=113 ∨ i=114 ∨ i=115 ∨ i=116 ∨ i=117 ∨ i=118 ∨
  i=119 ∨ i=120 ∨ i=121 ∨ i=122 ∨ i=123 ∨ i=124 ∨ i=125 := by decide

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
