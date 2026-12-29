module

public import Cyc22DigitsLabelCentralFlatJetBlend
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- Alternating border expansion using three brackets with a common vector. -/
@[expose] def border (a h x y z : Vec R) : R :=
  h 0 * br a y z - h 1 * br a x z + h 2 * br a x y

private theorem three_permute (x y z : Vec R) :
    br x y z + br y z x + br z x y -
        (br x z y + br z y x + br y x z) = 6*br x y z := by
  unfold br
  ring

private theorem two_permute (a h x y z : Vec R) :
    h 0 * (br a y z - br a z y) - h 1 * (br a x z - br a z x) +
      h 2 * (br a x y - br a y x) = 2*border a h x y z := by
  rw [border,br_swap a y z,br_swap a x z,br_swap a x y]
  ring

variable (w : ι → R) (f g : ι → Vec R)

/-- Ordered summation: any choice with a repeated key has zero
alternant. The factor six is retained, never divided away. -/
theorem full_product :
    (∑ x, ∑ y, ∑ z, w x*w y*w z * (br (f x) (f y) (f z) * br (g x) (g y) (g z))) =
      6 * br (rowMix w f g 0) (rowMix w f g 1) (rowMix w f g 2) := by
  have hp (x y z : ι) : w x*w y*w z * (br (f x) (f y) (f z) * br (g x) (g y) (g z)) =
      strand w f g 0 1 2 x y z + strand w f g 1 2 0 x y z + strand w f g 2 0 1 x y z -
      (strand w f g 0 2 1 x y z + strand w f g 2 1 0 x y z + strand w f g 1 0 2 x y z) := by
    unfold strand br
    ring
  simp only [hp,Finset.sum_sub_distrib,Finset.sum_add_distrib,weave]
  exact three_permute _ _ _

/-- The first frequency is fixed separately on the two
sides. This leaves only two free shared frequencies. -/
theorem double_product (a h : Vec R) :
    (∑ x, ∑ y, w x*w y * (br a (f x) (f y) * br h (g x) (g y))) =
      2 * border a h (rowMix w f g 0) (rowMix w f g 1) (rowMix w f g 2) := by
  have hp (x y : ι) : w x*w y * (br a (f x) (f y) * br h (g x) (g y)) =
      h 0 * (strandTwo w f g a 1 2 x y - strandTwo w f g a 2 1 x y) -
      h 1 * (strandTwo w f g a 0 2 x y - strandTwo w f g a 2 0 x y) +
      h 2 * (strandTwo w f g a 0 1 x y - strandTwo w f g a 1 0 x y) := by
    unfold strandTwo br
    ring
  have pull (r : R) (u : ι → ι → R) :
      (∑ x, ∑ y, r * u x y) = r * ∑ x, ∑ y, u x y := by simp only [Finset.mul_sum]
  simp only [hp,Finset.sum_sub_distrib,Finset.sum_add_distrib,pull,weave_two]
  exact two_permute a h (rowMix w f g 0) (rowMix w f g 1) (rowMix w f g 2)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
