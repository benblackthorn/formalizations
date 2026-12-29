module

import Cyc22ReverseMirrorTests
public import Cyc22PaleyBandSixUpperRimOdd
public import Cyc22PaleyBandSixQuartic

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
  renaming test_four → four_cut

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Rim

open Tied

variable {M P : Keys} {a b c d A B : F} {f g : Tape}

theorem skew_constant (hp : P.card = 4) (h : Quartic P 0 4 0 B) : B = 1 := by
  let Q := fun x : F => x^7-4*x^5+(16-B)*x^3+(-64+8*B)*x
  have he := four_cut hp 0 (64*B-8*B^2-1) 0 (256-48*B+B^2) (by
    intro x hx
    have hz : x^4+4*x^2+B = 0 := by rw [h x hx]; ring
    calc
      _ = x^11-x-(x^4+4*x^2+B)*Q x := by dsimp [Q]; ring
      _ = 0 := by rw [hz,(show ∀ t : F, t^11 = t by decide) x]; ring)
  apply Eq.symm
  apply sub_eq_zero.mp
  calc
    _ = (64*B-8*B^2-1)+8*(256-48*B+B^2) := by
      refine Reduce.eleven (-186+29*B) ?_
      ring
    _ = 0 := by rw [he.2.1,he.2.2.2]; ring

theorem skew_poles (h : NonPaley M P a b c d 4 1 f g) : P = Skew.poles := by
  refine identify_four (u := 2) (v := 5) h.cols ?_
  intro x hx
  calc
    _ = x^4+4*x^2+1 := by
      refine Reduce.eleven (-3*x^2+9) ?_
      ring
    _ = 0 := by rw [h.col_poly x hx]; ring

theorem skew_constants (h : NonPaley M P a b c d 4 1 f g) :
    f 0 0 = 9*f 0 4 ∧ f 0 2 = 4*f 0 4 := by
  refine ⟨?_,h.start.terms.two⟩
  apply mul_left_cancel₀ (by decide : (2:F) ≠ 0)
  rw [h.start.base]
  refine Reduce.eleven (-2*f 0 4) ?_
  ring

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
