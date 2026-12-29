module

public import Cyc22EraseFourClear

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- First input of a patch is the column, second the row. -/
abbrev Patch3 (R : Type*) := Key → Vec R
/-- Pair of vectors specifying a rank-one matrix. -/
abbrev Ray (R : Type*) := Vec R × Vec R

section
variable {R : Type*} [CommRing R]

/-- Addition of a scaled rank-one matrix to a patch. -/
@[expose] def addRay (z : R) (a : Ray R) (D : Patch3 R) : Patch3 R :=
  fun h i => D h i + z * (a.1 i * a.2 h)

/-- Pointwise scalar multiplication of the matrix patch. -/
@[expose] def dilate (z : R) (D : Patch3 R) : Patch3 R := fun h i => z * D h i

/-- Determinant of the patch on coordinates zero, one and two. -/
@[expose] def det3 (D : Patch3 R) : R := bracket 0 1 2 (D 0) (D 1) (D 2)

/-- Linear determinant variation in a rank-one direction. -/
@[expose] def deriv (a : Ray R) (D : Patch3 R) : R :=
  a.2 0 * bracket 0 1 2 a.1 (D 1) (D 2) -
  a.2 1 * bracket 0 1 2 a.1 (D 0) (D 2) +
  a.2 2 * bracket 0 1 2 a.1 (D 0) (D 1)

/-- Mixed determinant coefficient of two rank-one directions. -/
@[expose] def mixed (a b : Ray R) (D : Patch3 R) : R :=
  wedge 0 1 a.2 b.2 * bracket 0 1 2 a.1 b.1 (D 2) -
  wedge 0 2 a.2 b.2 * bracket 0 1 2 a.1 b.1 (D 1) +
  wedge 1 2 a.2 b.2 * bracket 0 1 2 a.1 b.1 (D 0)

/-- Product of the two three-vector determinants of three rays. -/
@[expose] def packet (a b c : Ray R) : R :=
  bracket 0 1 2 a.1 b.1 c.1 * bracket 0 1 2 a.2 b.2 c.2

theorem det_ray (z : R) (a : Ray R) (D : Patch3 R) :
    det3 (addRay z a D) = det3 D + z * deriv a D := by
  unfold det3 deriv bracket cubic addRay
  ring

theorem deriv_ray (z : R) (a b : Ray R) (D : Patch3 R) :
    deriv a (addRay z b D) = deriv a D + z * mixed a b D := by
  unfold deriv mixed wedge minorTwo bracket cubic addRay
  ring

theorem mixed_ray (z : R) (a b c : Ray R) (D : Patch3 R) :
    mixed a b (addRay z c D) = mixed a b D + z * packet a b c := by
  unfold mixed packet wedge minorTwo bracket cubic addRay
  ring

theorem det_scale (z : R) (D : Patch3 R) :
    det3 (dilate z D) = z^3 * det3 D := by
  unfold det3 bracket cubic dilate
  ring

theorem deriv_scale (z : R) (a : Ray R) (D : Patch3 R) :
    deriv a (dilate z D) = z^2 * deriv a D := by
  unfold deriv bracket cubic dilate
  ring

theorem mixed_scale (z : R) (a b : Ray R) (D : Patch3 R) :
    mixed a b (dilate z D) = z * mixed a b D := by
  unfold mixed bracket cubic dilate
  ring

theorem push_three (x y z : R) (a b c : Ray R) (D : Patch3 R) :
    det3 (addRay x a (addRay y b (addRay z c D))) =
    det3 D + x * deriv a D + y * deriv b D + z * deriv c D +
      x*y * mixed a b D + x*z * mixed a c D + y*z * mixed b c D +
      x*y*z * packet a b c := by
  simp only [det_ray, deriv_ray, mixed_ray]
  ring

end

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
