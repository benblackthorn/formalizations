module

public import Cyc22DigitsLabelCentralFlatJetDuoFour

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Four relative orders beyond the two cubic Vandermonde
factors. D is the mean shift of the row triples, not of
the column pair. a and d are raw column square sums. -/
abbrev driftFourth (a d c D x z U V : F) : F :=
  8*((a+1)*x^2+(d+1)*z^2)+(10+5*c)*x*z+
  3*D*((-a+c+8)*U-(-d+4*c+8)*V)-
  D^2*((a+2+9*c)*x+(d+2-c)*z)+D^4*(3*c+7)

/-- Moment relations between the two triples and their mean displacement. -/
structure DriftJets (a d c D x z U V : F) : Prop where
  sum : x+z = -D^2
  skew : c ≠ 0 → U+V = 5*D*(x-z)
  last : driftFourth a d c D x z U V = 0

variable {a d c D x z U V : F} {y t : Labels}

theorem DriftJets.nodrop
    (h : DriftJets a d c D (sqr y) (sqr t) (cub y) (cub t))
    (hy : Clean y) (ht : Clean t) (ha : a+d = 10) : D ≠ 0 := by
  rintro rfl
  have hs := h.sum
  rw [show -(0 : F)^2 = 0 by decide] at hs
  by_cases hc : c = 0
  · have he := h.last
    rw [hc,eq_neg_of_add_eq_zero_right hs] at he
    have hk : (86 : F)*sqr y^2 = 0 := by
      calc
        _ = (8*((a+d)+2)-10)*sqr y^2 := by rw [ha]; ring
        _ = driftFourth a d 0 0 (sqr y) (-sqr y) (cub y) (cub t) := by
          unfold driftFourth
          ring
        _ = 0 := he
    exact (mul_ne_zero (by decide : (86 : F) ≠ 0) (pow_ne_zero 2 (shape hy).1)) hk
  have hu := h.skew hc
  rw [mul_zero,zero_mul] at hu
  apply opposite hy ht hs
  rw [eq_neg_of_add_eq_zero_left hu,neg_eq_zero]

theorem DriftJets.scale (h : DriftJets a d c D x z U V) (s : F) :
    DriftJets a d c (s*D) (s^2*x) (s^2*z) (s^3*U) (s^3*V) := by
  constructor
  · rw [← mul_add,h.sum]
    ring
  · intro hc
    rw [← mul_add,h.skew hc]
    ring
  · calc
      _ = s^4*driftFourth a d c D x z U V := by unfold driftFourth; ring
      _ = _ := by rw [h.last,mul_zero]

theorem DriftJets.unit (h : DriftJets a d c D x z U V) (hd : D ≠ 0) :
    DriftJets a d c 1 (D⁻¹^2*x) (D⁻¹^2*z) (D⁻¹^3*U) (D⁻¹^3*V) := by
  simpa only [inv_mul_cancel₀ hd] using h.scale D⁻¹

theorem Shape.flip (h : Shape x U) : Shape x (-U) := by
  exact ⟨h.1,neg_eq_zero.trans h.2.1,fun hn => by
    rw [neg_sq]
    exact h.2.2 (mt neg_eq_zero.mpr hn)⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
