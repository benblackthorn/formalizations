module

public import Cyc22EraseFourLeg

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Coefficient vector indexed by the jet keys. -/
abbrev Vec (R : Type*) := Key → R

section
variable {R : Type*} [CommRing R]

/-- Alternating two-coordinate product of two vectors. -/
@[expose] def wedge (j l : Key) (f g : Vec R) : R := minorTwo (f j) (g j) (f l) (g l)

/-- Three-coordinate determinant of three vectors. -/
@[expose] def bracket (j l c : Key) (f g h : Vec R) : R :=
  cubic (f j) (g j) (h j) (f l) (g l) (h l) (f c) (g c) (h c)

/-- Pointwise scalar multiplication of a key-indexed vector. -/
@[expose] def times (r : R) (f : Vec R) : Vec R := fun x => r * f x

theorem wedge_scale (j l : Key) (r s : R) (f g : Vec R) :
    wedge j l (times r f) (times s g) = r*s*wedge j l f g := by
  unfold wedge times minorTwo
  ring

theorem bracket_scale (j l c : Key) (r s t : R) (f g h : Vec R) :
    bracket j l c (times r f) (times s g) (times t h) = r*s*t*bracket j l c f g h := by
  unfold bracket times cubic
  ring

theorem wedge_shear (j l : Key) (r : R) (f g : Vec R) :
    wedge j l f (f + times r g) = r*wedge j l f g := by
  simp only [wedge, minorTwo, Pi.add_apply, times]
  ring

theorem bracket_shear (j l c : Key) (r : R) (f g h : Vec R) :
    bracket j l c f (f + times r g) (f + times r h) = r^2 * bracket j l c f g h := by
  simp only [bracket, cubic, Pi.add_apply, times]
  ring

/-- After the two subtractions both constant columns are multiples of
the very same quadratic difference. The next factor is forced over ℤ. -/
theorem bracket_cross (j l c : Key) (r s u : R) (f d g h : Vec R) :
    u ∣ bracket j l c f (times r d + times u g) (times s d + times u h) := by
  refine ⟨bracket j l c f g (times s d + times u h) + bracket j l c f (times r d) h, ?_⟩
  simp only [bracket, cubic, Pi.add_apply, times]
  ring
end

/-- Column polynomial evaluated with its own remainder term. -/
@[expose] def stem (m : ℕ) (v : Key) : Vec P := fun x => col m x v (rem m x v)
/-- Difference of two remainder vectors. -/
@[expose] def rest (m n : ℕ) (v : Key) : Vec P := fun x => rem n x v - rem m x v
/-- Geometric difference times the square vector plus the scaled remainder difference. -/
@[expose] def delta (m n : ℕ) (v : Key) : Vec P :=
  times (geom n - geom m) (fun x => sqr x v) + times B (rest m n v)

theorem shear (m n : ℕ) (v : Key) : stem n v = stem m v + times B (delta m n v) := by
  funext x
  simp only [stem, col, Pi.add_apply, times, delta, rest]
  ring

theorem core (m n r : ℕ) (v j l c : Key) :
    B^3 ∣ bracket j l c (stem m v) (stem n v) (stem r v) := by
  rw [shear m n, shear m r, bracket_shear]
  obtain ⟨z,h⟩ := bracket_cross j l c (geom n - geom m) (geom r - geom m) B
    (stem m v) (fun x => sqr x v) (rest m n v) (rest m r v)
  refine ⟨z, ?_⟩
  unfold delta
  rw [h]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
