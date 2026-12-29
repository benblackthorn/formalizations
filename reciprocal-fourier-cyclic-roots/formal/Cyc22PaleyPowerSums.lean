module

public import Cyc22PaleyPowerForcing

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

open Legendre.Kary.Signed.C22PrimeNewton (atValue atValue_X zero_of_two_values)

/-- Four initial power sums with a common value. -/
structure FourPowers (N : Keys) (a : F) : Prop where
  one : (∑ i ∈ N, i) = a
  two : (∑ i ∈ N, i^2) = a
  three : (∑ i ∈ N, i^3) = a
  four : (∑ i ∈ N, i^4) = a

theorem forced_powers {P N T : Keys} (b : SplitNine P N)
    (h : OrderMoments P N T) (hc : T.card = 5) : FourPowers N (∑ i ∈ N, i) := by
  obtain ⟨h₂,h₃,h₄⟩ := forced_three h hc
  exact ⟨rfl,unsigned_of_shift b 2 all_moments.1 h₂,
    unsigned_of_shift b 3 all_moments.2.1 h₃,unsigned_of_shift b 4 all_moments.2.2 h₄⟩

/-- 24 times a monic degree-four polynomial. No division in F. -/
@[expose] def quartic24 (a x : F) : F :=
  24*x^4 - 24*a*x^3 + 12*a*(a-1)*x^2 - 4*a*(a-1)*(a-2)*x + a*(a-1)*(a-2)*(a-3)

/-- Newton expansion for four entries, with the power sums shown
separately so their equality is used only in the next step. -/
@[expose] def newtonExpansion (a b c d X : F) : F :=
  24*X^4 - 24*a*X^3 + 12*(a^2-b)*X^2 - 4*(a^3-3*a*b+2*c)*X +
    (a^4-6*a^2*b+3*b^2+8*a*c-6*d)

theorem expansion_diagonal (a X : F) :
    newtonExpansion a a a a X = quartic24 a X := by
  unfold newtonExpansion quartic24
  ring

theorem expansion_product (x y z w X : F) :
    newtonExpansion (x+y+z+w) (x^2+y^2+z^2+w^2)
      (x^3+y^3+z^3+w^3) (x^4+y^4+z^4+w^4) X =
    24*(X-x)*(X-y)*(X-z)*(X-w) := by
  unfold newtonExpansion
  ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
