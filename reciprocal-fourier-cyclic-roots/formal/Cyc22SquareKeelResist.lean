module

public import Cyc22SquareKeelPeriod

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

/-- Necessity only. The first nonzero image suffices to reject. -/
@[expose] def passes (P : Profile) (Z : FourSet) : Bool :=
  decide (evaluate (ray 1) P Z=0) &&
  decide (evaluate (ray 2) P Z=0) &&
  decide (evaluate (ray 3) P Z=0) &&
  decide (evaluate (ray 4) P Z=0) &&
  decide (evaluate (ray 5) P Z=0) &&
  decide (evaluate (ray 6) P Z=0) &&
  decide (evaluate (ray 7) P Z=0) &&
  decide (evaluate (ray 8) P Z=0) &&
  decide (evaluate (ray 9) P Z=0) &&
  decide (evaluate (ray 10) P Z=0)

theorem passes_of_zero {q : ℂ} (hq : IsPrimitiveRoot q 22) {P : Profile} {Z : FourSet}
    (h : evaluate (W q) P Z=0) : passes P Z=true := by
  have e := all_places hq h
  simp [passes,e 1 (by decide),
    e 2 (by decide),
    e 3 (by decide),
    e 4 (by decide),
    e 5 (by decide),
    e 6 (by decide),
    e 7 (by decide),
    e 8 (by decide),
    e 9 (by decide),
    e 10 (by decide)]

theorem passes_of_labels {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {P : Profile} {Z : FourSet} {k : ℕ}
    (lo : presents U l (Z.keys)ᶜ Y) (hi : presents V f P.M P.N)
    (p : P.check k) (z : Z.keys.card=4) (ab : Z.a≠Z.b)
    (bad : (block q U V).rank<9) : passes P Z=true :=
  passes_of_zero hq ((rank_check hq lo hi p z ab).mp bad)

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
