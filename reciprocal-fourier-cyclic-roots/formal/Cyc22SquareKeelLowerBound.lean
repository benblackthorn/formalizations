module

public import Cyc22SquareKeelDescending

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

/-- A one-sided guard in original order. Transpose is used for the rank
proof only. There is no transposed contribution to the directed filter. -/
theorem excluded {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {L H : Shore} {l f : Bool} {M N X Y : Finset Key}
    (lo : presents L l X Y) (hi : presents H f M N)
    (x : X.card≤10) (y : Y.card≤X.card) (m : M.card≤X.card)
    (hp : permits M N X.card Y.card) :
    (block q L H).rank=H.card := by
  rw [← at_transpose]
  exact rank_of_dead hq hi lo (dead_if_permitted hq x y m hp)

theorem necessary {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {L H : Shore} {l f : Bool} {M N X Y : Finset Key}
    (lo : presents L l X Y) (hi : presents H f M N)
    (x : X.card≤10) (y : Y.card≤X.card) (m : M.card≤X.card)
    (h : (block q L H).rank < H.card) :
    ¬ permits M N X.card Y.card :=
  fun p => (Nat.ne_of_lt h) (excluded hq lo hi x y m p)

end Keel

end Regular

end Grading

end Cyc22.Rect
