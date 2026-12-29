module

public import Cyc22DigitsLabelCentralFlatJetWindow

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
variable (p : Profile a k r s t) (q : Profile b l u v w)

include p q

theorem window_eight :
    sample (conv a b) 8 = (560*(r+u)^2 + 70*(s+v))*k*l := by
  calc
    _ = 14*(k*(4*sample b 5) + l*(4*sample a 5)) + 70*(4*r*k)*(4*u*l) := by
      rw [window p q,show Finset.Icc 3 (8-3 : ℕ) = {3,4,5} by decide,
        Finset.sum_insert (by decide),Finset.sum_pair (by decide)]
      norm_num [p.three,p.four,q.three,q.four,show Nat.choose 8 3 = 56 by decide,
        show Nat.choose 8 4 = 70 by decide,show Nat.choose 8 5 = 56 by decide]; ring
    _ = _ := by rw [p.five,q.five]; ring

theorem window_nine :
    sample (conv a b) 9 =
      (1680*(r+u)^3 + 630*(r+u)*(s+v) + 252*(t+w))*k*l := by
  calc
    _ = 42*(k*(2*sample b 6) + l*(2*sample a 6)) +
        126*(r*k*(4*sample b 5) + u*l*(4*sample a 5)) := by
      rw [window p q,show Finset.Icc 3 (9-3 : ℕ) = {3,4,5,6} by decide,
        Finset.sum_insert (by decide),Finset.sum_insert (by decide),
        Finset.sum_pair (by decide)]
      norm_num [p.three,p.four,q.three,q.four,show Nat.choose 9 3 = 84 by decide,
        show Nat.choose 9 4 = 126 by decide,show Nat.choose 9 5 = 126 by decide,
        show Nat.choose 9 6 = 84 by decide]; ring
    _ = _ := by rw [p.six,q.six,p.five,q.five]; ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
