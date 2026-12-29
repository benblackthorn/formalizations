module

public import Cyc22SquareKeelUngated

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

theorem tests {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l f : Bool} {a : Head} {Z : FourSet}
    (lo : presents U l (Z.keys)ᶜ Y) (hi : presents V f a.profile.M a.profile.N)
    (data : sortedData a Z)
    (bad : (block q U V).rank<9) :
    a.first=0 ∧ passes a.profile Z=true := by
  obtain ⟨u,z⟩ := data
  obtain ⟨k,b⟩ := asc_keys z
  refine ⟨?_,passes_of_labels hq lo hi u.2 k b bad⟩
  cases e : a.side with
  | none =>
    have ne := head_three u.1
    unfold Head.first
    rw [e]
    exact first_test hq lo hi u.2 k bad
      (by rewrite [Head.profile,e]; rfl) ne.1 ne.2.1 ne.2.2
  | some r =>
    have ne := ratio_distinct r
    unfold Head.first
    rw [e]
    exact first_test hq lo hi u.2 k bad
      (by rewrite [Head.profile,e]; rfl) (by decide : (0:Key)≠1)
      ne.1.symm ne.2.symm

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
