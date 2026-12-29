module

public import Cyc22EraseFourPerturb

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

variable {R : Type*} [CommRing R]

/-- We use exp(30z) through order six: all six factorials are cancelled
in ℤ, and 30 is invertible modulo 11. D is an arbitrary seventh-order tail. -/
@[expose] def trunk (z : R) (S : ℕ → Ray R) (D : Patch3 R) :=
  addRay (33750*z^4) (S 4) (addRay (202500*z^5) (S 5)
    (addRay (1012500*z^6) (S 6) (dilate (z^7) D)))

/-- First three rank-one terms added to the higher-order part of the patch. -/
@[expose] def front (z : R) (S : ℕ → Ray R) (D : Patch3 R) :=
  addRay (30*z) (S 1) (addRay (450*z^2) (S 2)
    (addRay (4500*z^3) (S 3) (trunk z S D)))

theorem trunk_det (z : R) (S : ℕ → Ray R) (D : Patch3 R) :
    ∃ r : R, det3 (trunk z S D) = z^12*r := by
  let F := addRay 33750 (S 4) (addRay (202500*z) (S 5)
    (addRay (1012500*z^2) (S 6) (dilate (z^3) D)))
  have e : trunk z S D = dilate (z^4) F := by
    funext i j
    simp only [trunk,F,dilate,addRay]
    ring
  refine ⟨det3 F, ?_⟩
  rw [e,det_scale]
  ring

/-- The two leading fourth-order columns are proportional. Merely
bounding both by fourth order would lose the last needed digit. -/
theorem trunk_deriv (z : R) (S : ℕ → Ray R) (D : Patch3 R) (a : Ray R) :
    ∃ r : R, deriv a (trunk z S D) = z^9*r := by
  let F := addRay 202500 (S 5) (addRay (1012500*z) (S 6) (dilate (z^2) D))
  have e : trunk z S D = addRay (33750*z^4) (S 4) (dilate (z^5) F) := by
    funext i j
    simp only [trunk,F,dilate,addRay]
    ring
  refine ⟨z * deriv a F + 33750 * mixed a (S 4) F, ?_⟩
  rw [e,deriv_ray,deriv_scale,mixed_scale]
  ring

theorem trunk_mixed (z : R) (S : ℕ → Ray R) (D : Patch3 R) (a b : Ray R) :
    mixed a b (trunk z S D) =
    z^7*mixed a b D + 33750*z^4*packet a b (S 4) +
      202500*z^5*packet a b (S 5) + 1012500*z^6*packet a b (S 6) := by
  simp only [trunk,mixed_ray,mixed_scale]
  ring

/-- Seven determinant packets collected into a polynomial of degree at most three. -/
@[expose] def seven (z : R) (S : ℕ → Ray R) :=
  (30*450*4500) * packet (S 1) (S 2) (S 3) +
  (30*450*33750) * packet (S 1) (S 2) (S 4) * z +
  ((30*450*202500) * packet (S 1) (S 2) (S 5) +
   (30*4500*33750) * packet (S 1) (S 3) (S 4)) * z^2 +
  ((30*450*1012500) * packet (S 1) (S 2) (S 6) +
   (30*4500*202500) * packet (S 1) (S 3) (S 5) +
   (450*4500*33750) * packet (S 2) (S 3) (S 4)) * z^3

theorem seven_exact (z : R) (S : ℕ → Ray R) (D : Patch3 R) :
    ∃ r : R, det3 (front z S D) = z^6 * (seven z S + z^4*r) := by
  obtain ⟨d,e⟩ := trunk_det z S D
  obtain ⟨u,eu⟩ := trunk_deriv z S D (S 1)
  obtain ⟨v,ev⟩ := trunk_deriv z S D (S 2)
  obtain ⟨w,ew⟩ := trunk_deriv z S D (S 3)
  refine ⟨z^2*d + 30*u + 450*z*v + 4500*z^2*w +
    (30*450) * mixed (S 1) (S 2) D +
    (30*4500) * (z*mixed (S 1) (S 3) D + 1012500*packet (S 1) (S 3) (S 6)) +
    (450*4500) * (z^2*mixed (S 2) (S 3) D +
      202500*packet (S 2) (S 3) (S 5) + 1012500*z*packet (S 2) (S 3) (S 6)), ?_⟩
  rw [front,push_three,e,eu,ev,ew,trunk_mixed,trunk_mixed,trunk_mixed]
  unfold seven
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
