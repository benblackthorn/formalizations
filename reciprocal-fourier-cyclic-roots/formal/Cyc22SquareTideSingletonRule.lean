module

public import Cyc22SquareTideMirrored

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem singleton_rule {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {Z N : Finset Key} (z : Z.card=2)
    (v : 0∉N) (w : N.card≤5) (t : 0<N.card) :
    (block q (bed false Zᶜ {0}) (bed false (occupied N) N)).rank<10 ↔
      0∉Z ∧ duet Z N := by
  obtain ⟨a,b,d,rfl⟩ := Finset.card_eq_two.mp z
  rw [singleton_signed hq d v,same_shadow hq v d]
  constructor
  · rintro ⟨x,y,k⟩
    exact ⟨by simp [x.symm,y.symm],(shadow_rule v w t x y d).mp k⟩
  · rintro ⟨h,k⟩
    have x : a≠0 := by rintro rfl; exact h (by simp)
    have y : b≠0 := by rintro rfl; exact h (by simp)
    exact ⟨x,y,(shadow_rule v w t x y d).mpr k⟩

end Tide
end Regular
end Grading
end Cyc22.Rect
