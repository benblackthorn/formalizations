module

public import Cyc22PaleyReverseImpossible
public import Cyc22PaleyOppositeCount

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem eight_exhaust (q : C22ProjectiveRoot) : EightExhaust q := by
  intro U V hp hn
  by_contra he
  obtain ⟨hx,hy,ha,C,D,_,hc,hd,A,B,v⟩ := reverse_only hp hn he
  exact no_reverse_channels hx hy ha hc hd v

/-- Equality of finite sets on the original ordered labels at one q. -/
theorem eight_sites (q : C22ProjectiveRoot) :
    positiveSites q 8 10 = firstEight := eight_from_exhaust (eight_exhaust q)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
