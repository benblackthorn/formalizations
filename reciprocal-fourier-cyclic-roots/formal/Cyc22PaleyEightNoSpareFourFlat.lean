module

public import Cyc22PaleyEightNoSpareFourNine

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic renaming H → cut3

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

open FiveCut

variable {b c d g e f : F}

theorem flat_coefficients (h : ∀ t, cut3 e f t *
    (cut4 0 b c d t * cut4 0 b c g t) = 0) :
    e+2*b=0 ∧ f+2*c=0 ∧ b^2+d+g+2*b*e=0 ∧
    2*b*c+2*c*e+2*b*f=0 ∧ c^2+b*(d+g)+e*(b^2+d+g)+2*f*c=0 := by
  have z := compare9 (e+2*b) (f+2*c) (b^2+d+g+2*b*e)
    (2*b*c+2*c*e+2*b*f) (c^2+b*(d+g)+e*(b^2+d+g)+2*f*c)
    (c*(d+g)+e*2*b*c+f*(b^2+d+g)) (d*g+e*(c^2+b*(d+g))+f*2*b*c)
    (e*c*(d+g)+f*(c^2+b*(d+g))) (e*d*g+f*c*(d+g)) (f*d*g) (by
      intro x
      have k := h x
      unfold cut3 cut4 at k
      linear_combination k)
  exact ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1⟩

theorem flat_zero (h : ∀ t, cut3 e f t *
    (cut4 0 b c d t * cut4 0 b c g t) = 0) : e = 0 := by
  obtain ⟨i,j,k,l,m⟩ := flat_coefficients h
  have v : b*c = 0 := by
    apply mul_left_cancel₀ (by decide : (6:F) ≠ 0)
    linear_combination 2*c*i + 2*b*j - l
  have u : b = 0 := by
    rcases mul_eq_zero.mp v with x | x
    · exact x
    subst c
    by_contra o
    apply mul_ne_zero (by decide : (5:F) ≠ 0) (pow_ne_zero 3 o)
    linear_combination (d+g+3*b^2)*i - b*k - m
  rw [u,mul_zero,add_zero] at i
  exact i

theorem not_flat {X Y C D : Keys} {m : CentralFold.TripleJets.Labels} (f : Normal X Y C D)
    (hm : Clean m) (e : Sites m = missing X Y) : ¬ Flat X Y := by
  rintro ⟨_,_,_,_,l,r⟩
  exact three_not_pure (f.center hm e) hm (flat_zero (full_product f hm e l r))

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
