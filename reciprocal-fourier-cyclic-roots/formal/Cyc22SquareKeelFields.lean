module

public import Cyc22SquareKeelCrystals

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

/-- Coverage of increasing unmarked plans with the given two-key prefix. -/
abbrev firstHalf (k : Fin 36) :=
  ∀ w : Key,(prefixKeys k).2.val<w.val → ∀ t : Key,w.val<t.val →
    (Plan.mk none (prefixKeys k).1 (prefixKeys k).2 w t).profile.check 5 →
    ∃ i,quartz i=Plan.mk none (prefixKeys k).1 (prefixKeys k).2 w t

/-- Coverage of increasing marked plans with fixed mark and initial key. -/
abbrev lastHalf (r : Fin 12) (i : Key) :=
  ∀ j : Key,i.val<j.val → ∀ w : Key,j.val<w.val →
    (Plan.mk (some r) i j w 0).profile.check 5 →
    ∃ n,crystal r n=Plan.mk (some r) i j w 0

set_option maxRecDepth 4096 in
/-- Every normalized high option is explicitly examined. This test
uses neither the moment filter nor the affirmative arrays. -/
theorem firstHalf_all (k : Fin 36) : firstHalf k := by
  rcases slots36 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold firstHalf <;> decide +kernel

end Loose

end Keel

end Regular

end Grading

end Cyc22.Rect
