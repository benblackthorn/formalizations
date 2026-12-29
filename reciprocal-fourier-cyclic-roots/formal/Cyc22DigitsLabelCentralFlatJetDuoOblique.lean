module

public import Cyc22DigitsLabelCentralFlatJetDuoSlant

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

variable {c x z U V : F}

theorem slant_diag_value (c U : F) :
    driftFourth 5 5 c 1 5 5 U (-U) = (2587+88*c)+(18+15*c)*U := by
  unfold driftFourth
  ring

theorem slant_off (h : DriftJets 5 5 1 1 x z U V) (hx : Shape x U) (hz : Shape z V) :
    slantRoots x z U V := by
  have hs : x+z = -1 := by simpa only [one_pow] using h.sum
  have he : U+V = 5*(x-z) := by simpa only [mul_one] using h.skew (by decide)
  by_cases hg : 5*(x-z) = 0
  · obtain ⟨e,f,g⟩ := slant_diagonal hs he hg
    have hk := h.last
    rw [e,f,g,slant_diag_value,show (18 : F)+15*1 = 0 by decide,zero_mul,add_zero] at hk
    exact False.elim ((by decide : (2587 : F)+88*1 ≠ 0) hk)
  exact slant_nondiagonal hx hz hs he hg

theorem slant_on (h : DriftJets 5 5 9 1 x z U V) (hx : Shape x U) (hz : Shape z V) :
    x = 5 ∧ z = 5 ∧ U = 2 ∧ V = -2 := by
  have hs : x+z = -1 := by simpa only [one_pow] using h.sum
  have he : U+V = 5*(x-z) := by simpa only [mul_one] using h.skew (by decide)
  have hk := h.last
  by_cases hg : 5*(x-z) = 0
  · obtain ⟨e,f,g⟩ := slant_diagonal hs he hg
    rw [e,f,g,slant_diag_value,show (18 : F)+15*9 = -1 by decide,
      show (2587 : F)+88*9 = 2 by decide,neg_one_mul,← sub_eq_add_neg] at hk
    have hu := (sub_eq_zero.mp hk).symm
    exact ⟨e,f,hu,by rw [g,hu]⟩
  rcases slant_nondiagonal hx hz hs he hg with ⟨a,b,d,e⟩|⟨a,b,d,e⟩ <;>
    rw [a,b,d,e] at hk <;> exfalso <;> revert hk <;> decide

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
