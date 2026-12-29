module

public import Cyc22SquareKeelHeaders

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

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

/-- The first two *smallest* low vacancies, not the high vacancies.
No low endpoint, including 0, 1 or 10, is forbidden. -/
@[expose] def prefixKeys (k : Fin 36) : Key × Key :=
  match k.val with
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (0,4)
  | 4 => (0,5)
  | 5 => (0,6)
  | 6 => (0,7)
  | 7 => (0,8)
  | 8 => (1,2)
  | 9 => (1,3)
  | 10 => (1,4)
  | 11 => (1,5)
  | 12 => (1,6)
  | 13 => (1,7)
  | 14 => (1,8)
  | 15 => (2,3)
  | 16 => (2,4)
  | 17 => (2,5)
  | 18 => (2,6)
  | 19 => (2,7)
  | 20 => (2,8)
  | 21 => (3,4)
  | 22 => (3,5)
  | 23 => (3,6)
  | 24 => (3,7)
  | 25 => (3,8)
  | 26 => (4,5)
  | 27 => (4,6)
  | 28 => (4,7)
  | 29 => (4,8)
  | 30 => (5,6)
  | 31 => (5,7)
  | 32 => (5,8)
  | 33 => (6,7)
  | 34 => (6,8)
  | _ => (7,8)

theorem prefixes : ∀ a b : Key, a.val<b.val → b.val<9 →
    ∃ k,prefixKeys k=(a,b) := by decide +kernel

theorem bound11 : ∀ t : Key,t.val<11 := by decide +kernel

theorem slots36 : ∀ k : Fin 36,
    k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨
      k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 ∨ k=27 ∨
      k=28 ∨ k=29 ∨ k=30 ∨ k=31 ∨ k=32 ∨ k=33 ∨ k=34 ∨ k=35 := by decide +kernel

/-- Rejection of all increasing extensions of a prefix except the proposed quadruple. -/
abbrev window (u : Fin 40) (k : Fin 36) :=
  ∀ c : Key,(prefixKeys k).2.val<c.val →
  ∀ d : Key,c.val<d.val →
    (proposal u).2=some ⟨(prefixKeys k).1,(prefixKeys k).2,c,d⟩ ∨
    passes (proposal u).1.profile ⟨(prefixKeys k).1,(prefixKeys k).2,c,d⟩=false

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
