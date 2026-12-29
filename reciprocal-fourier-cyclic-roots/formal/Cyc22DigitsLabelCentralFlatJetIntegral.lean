module

import Cyc22DigitsLabelCentralFlatQuadLowPrice
public import Cyc22DigitsLabelCentralFlatJetOrbit
public import Cyc22DigitsLabelCentralFlatJetGate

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

variable {q : C22ProjectiveRoot} {y t : Labels} {A B : Signal} {N : Keys} {u v : F}

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Unwind
  renaming low_zero_of_mass_price → coin_zero

theorem integral_whole (ht : Clean t) (hy : Clean y)
    (w : ChannelsAt q (Sites t)ᶜ (Sites y) Nᶜ N A B) :
    signedWhole N y t = 0 := by
  apply coin_zero q (whole_mass N y t)
  simp only [signedWhole,map_sum,price_multiple,Int.cast_mul,shared,price_conv,orbit_price]
  exact whole_exterior ht hy w

theorem integral_border (ht : Clean t) (hy : Clean y) (m : Marks u v N)
    (w : ChannelsAt q (Sites t)ᶜ (Sites y) (bright v N) (dark u N) A B) :
    signedBorder N y t u v = 0 := by
  apply coin_zero q (border_mass N y t u v)
  simp only [signedBorder,map_sum,price_multiple,Int.cast_mul,crossed,price_conv,orbit_price]
  exact border_exterior ht hy m w

/-- Integer sign of a key lifted to the residue field. -/
abbrev fieldInk (N : Keys) (a : F) : F := (ink N a : F)

theorem whole_read (h : signedWhole N y t = 0) (j : ℕ) :
    (∑ a, ∑ b, ∑ c, fieldInk N a * fieldInk N b * fieldInk N c *
      sample (shared y t a b c) j) = 0 := by
  have he := congrArg (pairWith (fun i : F => i^j)) h
  simp only [signedWhole,map_sum,multiple_at,Int.cast_mul,map_zero] at he
  exact he

theorem border_read (h : signedBorder N y t u v = 0) (j : ℕ) :
    (∑ a, ∑ b, fieldInk N a * fieldInk N b * sample (crossed y t u v a b) j) = 0 := by
  have he := congrArg (pairWith (fun i : F => i^j)) h
  simp only [signedBorder,map_sum,multiple_at,Int.cast_mul,map_zero] at he
  exact he

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
