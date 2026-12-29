module

public import Cyc22SquareTenCharacter

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

variable {q : ℂ} {w : Frame.MapKey} {H Y M N : Finset Z}

/-- Character entry difference from a fixed reference row. -/
@[expose] def jump (a h y : Z) := Chi.entry h y - Chi.entry a y

/-- Proportionality of two character jumps at the selected columns. -/
@[expose] def collinear (a h i y z : Z) : Prop :=
  jump a h y * jump a i z = jump a h z * jump a i y

theorem Flat.equal (p : Flat q w (signs M N) H Y) (c : Classes M N)
    (hq : IsPrimitiveRoot q 22) {a h y : Z} (ha : a ∈ H) (hh : h ∈ H) (hy : y ∈ Y) :
    Chi.entry h y = Chi.entry a y := by
  obtain ⟨s,nz,e⟩ := c.complex hq w
  obtain ⟨t,eq⟩ := p y hy
  have same := (eq h hh).trans (eq a ha).symm
  rw [e,e] at same
  exact Int.cast_injective (mul_right_cancel₀ nz same)

theorem Line.cross (p : Line q w (signs M N) H Y) (c : Classes M N)
    (hq : IsPrimitiveRoot q 22) {a h i y z : Z} (ha : a ∈ H) (hh : h ∈ H) (hi : i ∈ H)
    (hy : y ∈ Y) (hz : z ∈ Y) : collinear a h i y z := by
  obtain ⟨s,nz,e⟩ := c.complex hq w
  have eq (l m : Z) :
      scan (signs M N) (span1 q w a l) (ray q w m) = (jump a l m : ℂ)*s := by
    unfold span1
    erw [scan_subL]
    change cell q w (signs M N) l m - cell q w (signs M N) a m = _
    rw [e,e,jump,Int.cast_sub,sub_mul]
  have r := p.base (.edge ha hh) (.edge ha hi) hy hz
  unfold SquareZero at r
  rw [eq h y,eq i z,eq h z,eq i y] at r
  have cut : ((jump a h y * jump a i z : ℤ) : ℂ) * (s*s) =
      ((jump a h z * jump a i y : ℤ) : ℂ) * (s*s) := by
    rw [Int.cast_mul,Int.cast_mul]
    refine Eq.trans ?_ (Eq.trans (sub_eq_zero.mp r) ?_) <;> ring
  exact Int.cast_injective (mul_right_cancel₀ (mul_ne_zero nz nz) cut)

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
