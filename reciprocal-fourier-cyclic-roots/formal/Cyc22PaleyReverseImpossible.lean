module

public import Cyc22PaleyReverseMoments

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

/-- There is no negative three-frequency word annihilating the signed
positive line. The two column words are allowed to meet. -/
theorem no_reverse_channels {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (hx : X.card = 4) (hy : Y.card = 4) (ha : Disjoint X Y)
    (hc : C.card = 7) (hd : D.card = 3) (v : ChannelsAt q X Y C D A B) : False := by
  obtain ⟨h,k,r,t,a,b,c,g,u,e⟩ := reverse_physical hx hy ha hc v
  exact no_triple_gap g (reverse_moments (reverse_orders e) hd (reverse_factor_ne g u))

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
