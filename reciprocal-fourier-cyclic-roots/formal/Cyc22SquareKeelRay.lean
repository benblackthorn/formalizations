module

public import Cyc22EraseLiveResidues
public import Cyc22SquareKeelIntegral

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

/-- Field of twenty-three elements for modular evaluation. -/
abbrev Place :=
  @Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck.Small

/-- Powers of 2 in the indicated order; legality is checked on keys. -/
@[expose] def light (x : Key) : Place :=
  match x.val with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 9
  | 6 => 18
  | 7 => 13
  | 8 => 3
  | 9 => 6
  | _ => 12

/-- Test character evaluated at a scaled residue. -/
@[expose] def ray (s x : Key) := light (s*x)

theorem light_add : ∀ x y : Key, light (x+y)=light x*light y := by decide

theorem light_one : ∀ x : Key, x≠0 → light x≠1 := by decide

theorem ray_wave (s : Key) : Wave (ray s) := by
  constructor
  · simpa only [ray,mul_zero] using (show light 0=1 by decide)
  · intro x y
    rw [ray,mul_add,light_add]; rfl

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
