module

public import Cyc22SquareTenJet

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
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound (wave)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
  (wave_order wave_pow)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
  (series E1 E2 E3 E4 series_pow integral_divisor phi B)
open Polynomial
namespace Residue

/-- Complex function on the eleven residues for the scan tests. -/
abbrev Ray11 :=
  Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound.Line
/-- Character function at the prescribed frequency of the affine frame. -/
@[expose] noncomputable def ray (q : ℂ) (w : Frame.MapKey) (a : Z) : Ray11 :=
  fun t => wave q w (a*t)

/-- Integer difference of the natural representatives of two residues. -/
@[expose] def dist (x a : Z) : ℤ := (x.val:ℤ) - a.val
/-- Product of the integer differences from two base positions. -/
@[expose] def cross (x a b : Z) : ℤ := dist x a * dist x b

/-- Difference of two character functions from one reference frequency. -/
@[expose] noncomputable def span1 (q : ℂ) (w : Frame.MapKey) (a x : Z) : Ray11 :=
  fun t => ray q w x t - ray q w a t

/-- Linear combination of first differences eliminating a second reference frequency. -/
@[expose] noncomputable def span2 (q : ℂ) (w : Frame.MapKey) (a b x : Z) : Ray11 :=
  fun t => dist b a * span1 q w a x t - dist x a * span1 q w a b t

/-- Combination of second differences weighted by paired integer displacements. -/
@[expose] noncomputable def span3 (q : ℂ) (w : Frame.MapKey) (a b c x : Z) : Ray11 :=
  fun t => cross c a b * span2 q w a b x t - cross x a b * span2 q w a b c t

/-- Linear leading factor scaled by thirty. -/
@[expose] def wing1 (a x : Z) := 30*(x-a)
/-- Product of the three pairwise differences scaled by 450. -/
@[expose] def wing2 (a b x : Z) := 450*(b-a)*(x-a)*(x-b)
/-- Product of the six pairwise differences scaled by 4500. -/
@[expose] def wing3 (a b c x : Z) := 4500*(b-a)*(c-a)*(c-b)*(x-a)*(x-b)*(x-c)

theorem dist_cast (x a : Z) : (dist x a : Z) = x - a := by
  have eq : ∀ z : Z, (z.val : Z) = z := by decide
  simp only [dist,Int.cast_sub,Int.cast_natCast,eq]

theorem cross_cast (x a b : Z) : (cross x a b : Z) = (x-a)*(x-b) := by
  rw [cross,Int.cast_mul,dist_cast,dist_cast]

variable {q : ℂ} {w : Frame.MapKey}

theorem one (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (a x t : Z) :
    Pack q w (span1 q w a x t) 0 (wing1 a x * t)
      (450*(x^2-a^2)*t^2) (4500*(x^3-a^3)*t^3) := by
  refine Pack.edit ((packet hq w (x*t)).sub (packet hq w (a*t))) ?_ ?_ ?_ ?_
  all_goals try simp only [wing1]
  all_goals ring

theorem two (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (a b x t : Z) :
    Pack q w (span2 q w a b x t) 0 0 (wing2 a b x * t^2)
      (4500*(b-a)*(x-a)*(x-b)*(x+a+b)*t^3) := by
  refine Pack.edit (((one hq w a x t).scale (dist b a)).sub
      ((one hq w a b t).scale (dist x a))) ?_ ?_ ?_ ?_
  all_goals simp only [dist_cast,wing1,wing2]
  all_goals ring

theorem three (hq : IsPrimitiveRoot q 22) (w : Frame.MapKey) (a b c x t : Z) :
    Pack q w (span3 q w a b c x t) 0 0 0 (wing3 a b c x * t^3) := by
  refine Pack.edit (((two hq w a b x t).scale (cross c a b)).sub
      ((two hq w a b c t).scale (cross x a b))) ?_ ?_ ?_ ?_
  all_goals simp only [cross_cast,wing2,wing3]
  all_goals ring

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
