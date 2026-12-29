module

public import Cyc22SquareTideCalibration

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

namespace Recovery
open Cyc22.Eleven
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- A ten by ten array of signed exponent marks. -/
abbrev SignedTen := Matrix (Fin 10) (Fin 10) Cyc22.Eleven.Mark

/-- Each integral permutation contributes at most one, not two, to
a signed bin difference. The general 11! bound is already sufficient. -/
theorem ten_small (A : SignedTen) : (bins A).Small :=
  small_bins A (by simp)

theorem at_marks {K : Type} [CommRing K] {z : K}
    (h : geom z=0) (A : SignedTen) :
    (sample A z).det=0 ↔ (bins A).value z=0 := by
  rw [Cyc22.Eleven.expansion A h]

theorem from_marks {q : ℂ} (hq : IsPrimitiveRoot q 22) (A : SignedTen)
    (h : (sample A (-q)).det=0) :
    ∀ i,(bins A).diff i=0 := by
  obtain ⟨a,b⟩ := primitive_data (negative11 hq)
  exact flat_of_zero (bins A) a b ((at_marks a A).mp h)

theorem exact_marks {q : ℂ} (hq : IsPrimitiveRoot q 22) (A : SignedTen) :
    (sample A (-q)).det=0 ↔
      (∀ i,(sample A (leftPlaces i)).det=0) ∧
      (∀ i,(sample A (rightPlaces i)).det=0) := by
  constructor
  · intro e
    have d := from_marks hq A e
    constructor
    · intro i
      have t := left_good.root i
      exact (at_marks t A).mpr (zero_of_flat _ t d)
    · intro i
      have t := right_good.root i
      exact (at_marks t A).mpr (zero_of_flat _ t d)
  · rintro ⟨l,r⟩
    have k := flat_of_places left_good right_good (bins A) (ten_small A)
      (fun i => (at_marks (left_good.root i) A).mp (l i))
      (fun i => (at_marks (right_good.root i) A).mp (r i))
    have h := (primitive_data (negative11 hq)).1
    exact (at_marks h A).mpr (zero_of_flat _ h k)

end Recovery
end Tide
end Regular
end Grading
end Cyc22.Rect
