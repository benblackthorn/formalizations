module

public import Cyc22DigitsLabelCentralFlatJetDuoSeventh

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

variable {a b : CoeffRow} {k r s t l u v w : F}

/-- At characteristic eleven the tenth moment is still
available, with two independent pure square terms. -/
abbrev fourthTest (D x z U : F) :=
  160*D^4+120*D^2*(x+z)+96*D*U+6*(x^2+z^2)+15*x*z

theorem ten_split (p : Profile a k r s t) (q : Profile b l u v w) :
    4*sample (conv a b) 10 =
      30*(k*(16*sample b 7)+l*(16*sample a 7))+
      1680*(r*k*(2*sample b 6)+u*l*(2*sample a 6))+
      63*(4*sample a 5)*(4*sample b 5) := by
  rw [window p q,show Finset.Icc 3 (10-3 : ℕ) = {3,4,5,6,7} by decide,
    Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),Finset.sum_pair (by decide)]
  norm_num [p.three,p.four,q.three,q.four,show Nat.choose 10 3 = 120 by decide,
    show Nat.choose 10 4 = 210 by decide,show Nat.choose 10 5 = 252 by decide,
    show Nat.choose 10 6 = 210 by decide,show Nat.choose 10 7 = 120 by decide]; ring

theorem window_ten (p : Profile a k r s t) (q : Profile b l u v w)
    (ha : 16*sample a 7 = sevenMoment k r s t)
    (hb : 16*sample b 7 = sevenMoment l u v w) :
    4*sample (conv a b) 10 = 105*fourthTest (r+u) s v (t+w)*k*l := by
  rw [ten_split p q,ha,hb,p.six,q.six,p.five,q.five]
  unfold sevenMoment fourthTest
  ring

/-- Fourth-order test with phase and centered moments of the four triples. -/
abbrev finalTest (y t x z : Labels) :=
  fourthTest (driftPhase y t x z) (sqr y*sqr x) (sqr t*sqr z) (cubic y t x z)

theorem phase_ten (y t x z : Labels) :
    4*sample (conv (rowAt y x) (rowAt (-t) z)) 10 =
      105*factor y t*(vdm x*vdm z*finalTest y t x z) := by
  rw [window_ten (row_profile y x) (row_profile (-t) z)
    (row_seven y x) (row_seven (-t) z),vdm_neg,phase_neg,sqr_neg,cub_neg]
  unfold factor finalTest driftPhase cubic
  simp only [neg_mul,sub_eq_add_neg]
  generalize vdm y = a₀, vdm t = b₀, vdm x = c₀, vdm z = d₀
  generalize fourthTest _ _ _ _ = T
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
